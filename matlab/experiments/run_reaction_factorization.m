function outputs = run_reaction_factorization(config_path)
%RUN_REACTION_FACTORIZATION Benchmark the exact reaction factorization.

root_dir = iclrexp.repository_root();
addpath(root_dir);
if nargin < 1 || isempty(config_path)
    config_path = fullfile(root_dir, 'configs', ...
        'reaction_factorization_confirmatory.json');
elseif ~isfile(config_path)
    config_path = fullfile(root_dir, config_path);
end
if ~isfile(config_path)
    error('Configuration file not found: %s', config_path);
end

config = jsondecode(fileread(config_path));
tag = char(config.name);
raw_dir = fullfile(root_dir, 'results', 'raw');
table_dir = fullfile(root_dir, 'results', 'tables');
figure_dir = fullfile(root_dir, 'results', 'figures');
log_dir = fullfile(root_dir, 'results', 'logs');
for folder = {raw_dir, table_dir, figure_dir, log_dir}
    if ~isfolder(folder{1}), mkdir(folder{1}); end
end

log_path = fullfile(log_dir, ['reaction_factorization_', tag, '.log']);
diary('off');
diary(log_path);
diary_cleanup = onCleanup(@() diary('off'));
fprintf('Reaction-factorization experiment: %s\n', tag);
fprintf('MATLAB %s on %s\n', version, computer);
fprintf('Configuration: %s\n\n', config_path);
copyfile(config_path, fullfile(raw_dir, ...
    ['config_reaction_factorization_', tag, '.json']));

[runs, summary, raw] = run_benchmark(config);
writetable(runs, fullfile(table_dir, ...
    ['reaction_factorization_runs_', tag, '.csv']));
writetable(summary, fullfile(table_dir, ...
    ['reaction_factorization_summary_', tag, '.csv']));

metadata.timestamp = char(datetime('now', 'TimeZone', 'local', ...
    'Format', 'yyyy-MM-dd''T''HH:mm:ssXXX'));
metadata.matlab_version = version;
metadata.computer = computer;
metadata.profile = tag;
metadata.scope = 'fully_observed_reaction_implementation';
metadata.note = ['Both paths compute the same finite-system reaction. ', ...
    'Timing excludes denoising and field contraction; memory numbers are ', ...
    'reaction-specific rather than total-process measurements.'];
write_json(fullfile(raw_dir, ...
    ['metadata_reaction_factorization_', tag, '.json']), metadata);

outputs.config = config;
outputs.runs = runs;
outputs.summary = summary;
outputs.metadata = metadata;
save(fullfile(raw_dir, ['reaction_factorization_', tag, '.mat']), ...
    'outputs', 'raw', '-v7.3');

plot_reaction_factorization(tag);
fprintf('\nReaction-factorization experiment %s completed.\n', tag);
end

function [runs, summary, raw] = run_benchmark(config)
dimension_sets = double(config.dimension_sets);
if isvector(dimension_sets)
    dimension_sets = reshape(dimension_sets, 1, []);
end
seeds = double(config.seeds(:));
nu = double(config.nu);
gamma = double(config.gamma);
correlation = double(config.iterate_correlation);
field_signal_scale = double(config.field_signal_scale);
field_noise_scale = double(config.field_noise_scale);
warmups = double(config.warmups);
repeats = double(config.repeats);
timing_batch = double(config.timing_batch);
core = iclrexp.make_core('mixed', [2, 2, 2], gamma);
channel_dimensions = size(core);
channel_dimensions(end + 1:3) = 1;

run_count = size(dimension_sets, 1) * numel(seeds);
rows = repmat(run_row_template(), run_count, 1);
raw.direct_seconds = cell(size(dimension_sets, 1), numel(seeds));
raw.factorized_seconds = cell(size(dimension_sets, 1), numel(seeds));
raw.core = core;
cursor = 0;

for size_index = 1:size(dimension_sets, 1)
    dimensions = dimension_sets(size_index, :);
    geometric_size = prod(dimensions)^(1 / 3);
    noise_variance = nu * geometric_size^2;
    fprintf('Size [%d %d %d]\n', dimensions);
    for seed_index = 1:numel(seeds)
        seed = seeds(seed_index);
        rng(seed, 'twister');
        previous = cell(3, 1);
        current = cell(3, 1);
        fields = cell(3, 1);
        for mode = 1:3
            previous{mode} = randn( ...
                dimensions(mode), channel_dimensions(mode));
            innovation = randn( ...
                dimensions(mode), channel_dimensions(mode));
            current{mode} = correlation * previous{mode} ...
                + sqrt(1 - correlation^2) * innovation;
            fields{mode} = field_signal_scale * current{mode} ...
                + field_noise_scale * randn( ...
                dimensions(mode), channel_dimensions(mode));
        end
        precision_inputs = iclrexp.factorized_covariances( ...
            current, core, noise_variance);
        row_jacobians = cell(3, 1);
        minimum_eigenvalue = inf;
        for mode = 1:3
            [~, row_jacobians{mode}] = ...
                iclrexp.rademacher_posterior_rows( ...
                fields{mode}, precision_inputs{mode});
            for row = 1:dimensions(mode)
                minimum_eigenvalue = min(minimum_eigenvalue, min(eig( ...
                    row_jacobians{mode}(:, :, row))));
            end
        end

        for warmup = 1:warmups
            sink = iclrexp.row_explicit_reactions( ...
                previous, current, row_jacobians, core, ...
                noise_variance); %#ok<NASGU>
            sink = iclrexp.factorized_reactions( ...
                previous, current, row_jacobians, core, ...
                noise_variance); %#ok<NASGU>
        end

        direct_seconds = zeros(repeats, 1);
        factorized_seconds = zeros(repeats, 1);
        for repetition = 1:repeats
            if mod(size_index + seed_index + repetition, 2) == 1
                [direct, direct_seconds(repetition)] = timed_reaction( ...
                    @() iclrexp.row_explicit_reactions( ...
                    previous, current, row_jacobians, core, ...
                    noise_variance), timing_batch);
                [factorized, factorized_seconds(repetition)] = ...
                    timed_reaction(@() iclrexp.factorized_reactions( ...
                    previous, current, row_jacobians, core, ...
                    noise_variance), timing_batch);
            else
                [factorized, factorized_seconds(repetition)] = ...
                    timed_reaction(@() iclrexp.factorized_reactions( ...
                    previous, current, row_jacobians, core, ...
                    noise_variance), timing_batch);
                [direct, direct_seconds(repetition)] = timed_reaction( ...
                    @() iclrexp.row_explicit_reactions( ...
                    previous, current, row_jacobians, core, ...
                    noise_variance), timing_batch);
            end
        end

        identity_error = cell_relative_error(direct, factorized);
        dispersion = row_covariance_dispersion(row_jacobians);
        row_covariance_elements = sum( ...
            dimensions .* (channel_dimensions.^2));
        average_covariance_elements = sum(channel_dimensions.^2);
        direct_ambient_elements = 0;
        for output_mode = 1:3
            direct_ambient_elements = max(direct_ambient_elements, ...
                prod(dimensions((1:3) ~= output_mode)));
        end
        factorized_statistic_elements = 3 * sum(channel_dimensions.^2);

        cursor = cursor + 1;
        row = run_row_template();
        row.size_index = size_index;
        row.i1 = dimensions(1);
        row.i2 = dimensions(2);
        row.i3 = dimensions(3);
        row.geometric_size = geometric_size;
        row.seed = seed;
        row.direct_median_seconds = median(direct_seconds);
        row.factorized_median_seconds = median(factorized_seconds);
        row.speedup = row.direct_median_seconds ...
            / max(row.factorized_median_seconds, eps);
        row.reaction_relative_error = identity_error;
        row.row_covariance_dispersion = dispersion;
        row.minimum_posterior_covariance_eigenvalue = minimum_eigenvalue;
        row.row_covariance_storage_megabytes = ...
            8 * row_covariance_elements / 2^20;
        row.mode_average_storage_kilobytes = ...
            8 * average_covariance_elements / 2^10;
        row.row_covariance_storage_ratio = row_covariance_elements ...
            / max(average_covariance_elements, 1);
        row.direct_ambient_workspace_megabytes = ...
            8 * direct_ambient_elements / 2^20;
        row.factorized_statistic_kilobytes = ...
            8 * factorized_statistic_elements / 2^10;
        rows(cursor) = row;
        raw.direct_seconds{size_index, seed_index} = direct_seconds;
        raw.factorized_seconds{size_index, seed_index} = factorized_seconds;
        fprintf(['  seed %d: error %.3e, dispersion %.3f, ', ...
            'speedup %.2fx\n'], seed, identity_error, dispersion, ...
            row.speedup);
    end
end

raw.dimension_sets = dimension_sets;
raw.seeds = seeds;
raw.nu = nu;
raw.gamma = gamma;
raw.correlation = correlation;
raw.warmups = warmups;
raw.repeats = repeats;
runs = struct2table(rows);
summary = summarize_runs(runs, dimension_sets);
end

function [value, seconds] = timed_reaction(function_handle, batch)
timer = tic;
for iteration = 1:batch
    value = function_handle();
end
seconds = toc(timer) / batch;
end

function summary = summarize_runs(runs, dimension_sets)
rows = repmat(summary_row_template(), size(dimension_sets, 1), 1);
for size_index = 1:size(dimension_sets, 1)
    data = runs(runs.size_index == size_index, :);
    row = summary_row_template();
    row.size_index = size_index;
    row.i1 = dimension_sets(size_index, 1);
    row.i2 = dimension_sets(size_index, 2);
    row.i3 = dimension_sets(size_index, 3);
    row.geometric_size = prod(dimension_sets(size_index, :))^(1 / 3);
    row.seed_count = height(data);
    [row.mean_direct_seconds, row.se_direct_seconds] = ...
        mean_and_se(data.direct_median_seconds);
    [row.mean_factorized_seconds, row.se_factorized_seconds] = ...
        mean_and_se(data.factorized_median_seconds);
    [row.mean_speedup, row.se_speedup] = mean_and_se(data.speedup);
    row.median_speedup = median(data.speedup);
    row.maximum_reaction_relative_error = ...
        max(data.reaction_relative_error);
    [row.mean_row_covariance_dispersion, ...
        row.se_row_covariance_dispersion] = ...
        mean_and_se(data.row_covariance_dispersion);
    row.minimum_posterior_covariance_eigenvalue = ...
        min(data.minimum_posterior_covariance_eigenvalue);
    row.row_covariance_storage_megabytes = ...
        data.row_covariance_storage_megabytes(1);
    row.mode_average_storage_kilobytes = ...
        data.mode_average_storage_kilobytes(1);
    row.row_covariance_storage_ratio = ...
        data.row_covariance_storage_ratio(1);
    row.direct_ambient_workspace_megabytes = ...
        data.direct_ambient_workspace_megabytes(1);
    row.factorized_statistic_kilobytes = ...
        data.factorized_statistic_kilobytes(1);
    rows(size_index) = row;
end
summary = struct2table(rows);
end

function value = cell_relative_error(left, right)
numerator = 0;
denominator = 0;
for index = 1:numel(left)
    numerator = numerator + norm(left{index} - right{index}, 'fro')^2;
    denominator = denominator + norm(right{index}, 'fro')^2;
end
value = sqrt(numerator / max(denominator, eps));
end

function value = row_covariance_dispersion(row_covariances)
numerator = 0;
denominator = 0;
for mode = 1:numel(row_covariances)
    average = mean(row_covariances{mode}, 3);
    for row = 1:size(row_covariances{mode}, 3)
        difference = row_covariances{mode}(:, :, row) - average;
        numerator = numerator + norm(difference, 'fro')^2;
        denominator = denominator ...
            + norm(row_covariances{mode}(:, :, row), 'fro')^2;
    end
end
value = sqrt(numerator / max(denominator, eps));
end

function [average, standard_error] = mean_and_se(values)
values = values(isfinite(values));
if isempty(values)
    average = NaN;
    standard_error = NaN;
elseif isscalar(values)
    average = values;
    standard_error = 0;
else
    average = mean(values);
    standard_error = std(values, 0) / sqrt(numel(values));
end
end

function write_json(path, value)
file = fopen(path, 'w');
if file < 0, error('Could not write %s.', path); end
cleanup = onCleanup(@() fclose(file));
fprintf(file, '%s\n', jsonencode(value, 'PrettyPrint', true));
end

function row = run_row_template()
row = struct('size_index', 0, 'i1', 0, 'i2', 0, 'i3', 0, ...
    'geometric_size', 0, 'seed', 0, ...
    'direct_median_seconds', 0, 'factorized_median_seconds', 0, ...
    'speedup', 0, 'reaction_relative_error', 0, ...
    'row_covariance_dispersion', 0, ...
    'minimum_posterior_covariance_eigenvalue', 0, ...
    'row_covariance_storage_megabytes', 0, ...
    'mode_average_storage_kilobytes', 0, ...
    'row_covariance_storage_ratio', 0, ...
    'direct_ambient_workspace_megabytes', 0, ...
    'factorized_statistic_kilobytes', 0);
end

function row = summary_row_template()
row = struct('size_index', 0, 'i1', 0, 'i2', 0, 'i3', 0, ...
    'geometric_size', 0, 'seed_count', 0, ...
    'mean_direct_seconds', 0, 'se_direct_seconds', 0, ...
    'mean_factorized_seconds', 0, 'se_factorized_seconds', 0, ...
    'mean_speedup', 0, 'se_speedup', 0, 'median_speedup', 0, ...
    'maximum_reaction_relative_error', 0, ...
    'mean_row_covariance_dispersion', 0, ...
    'se_row_covariance_dispersion', 0, ...
    'minimum_posterior_covariance_eigenvalue', 0, ...
    'row_covariance_storage_megabytes', 0, ...
    'mode_average_storage_kilobytes', 0, ...
    'row_covariance_storage_ratio', 0, ...
    'direct_ambient_workspace_megabytes', 0, ...
    'factorized_statistic_kilobytes', 0);
end
