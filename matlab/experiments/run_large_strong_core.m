function outputs = run_large_strong_core(config_path)
%RUN_LARGE_STRONG_CORE Extend the gamma=1 finite-size calibration.
%
% The run is deliberately separate from run_all. It reuses the paper
% finite-size model and records block-level diagnostics for Q, K, Omega,
% and residual moments. Per-size SE and per-seed AMP checkpoints make a
% long CPU run resumable without modifying the original paper artifacts.

if nargin < 1
    config_path = fullfile('configs', 'large_strong_core.json');
end
[config, source_config_path] = iclrexp.load_config(config_path);
validate_large_config(config);
config_path = iclrexp.portable_config_path(source_config_path);

root_dir = iclrexp.repository_root();
raw_dir = fullfile(root_dir, 'results', 'raw');
table_dir = fullfile(root_dir, 'results', 'tables');
log_dir = fullfile(root_dir, 'results', 'logs');
if ~isfolder(raw_dir), mkdir(raw_dir); end
if ~isfolder(table_dir), mkdir(table_dir); end
if ~isfolder(log_dir), mkdir(log_dir); end

tag = char(config.name);
checkpoint_dir = fullfile(raw_dir, ...
    ['large_strong_core_', tag, '_checkpoints']);
if ~isfolder(checkpoint_dir), mkdir(checkpoint_dir); end
copyfile(source_config_path, fullfile(raw_dir, ...
    ['config_large_strong_core_', tag, '.json']));

log_file = fullfile(log_dir, ['large_strong_core_', tag, '.log']);
diary(log_file);
diary_cleanup = onCleanup(@() diary('off'));

dimension_sets = double(config.dimension_sets);
if isvector(dimension_sets)
    dimension_sets = reshape(dimension_sets, 1, []);
end
seeds = double(config.seeds(:));
T = double(config.horizon);
core = iclrexp.make_core('mixed', [2, 2, 2], double(config.gamma));
reuse_checkpoints = logical(config.resume);

pooled_parts = cell(size(dimension_sets, 1), numel(seeds));
block_parts = cell(size(dimension_sets, 1), numel(seeds));
reaction_parts = cell(size(dimension_sets, 1), numel(seeds));
residual_parts = cell(size(dimension_sets, 1), numel(seeds));
raw.by_size = cell(size(dimension_sets, 1), 1);
se_runtime_seconds = zeros(size(dimension_sets, 1), 1);

fprintf('Large strong-core calibration: gamma=%.3g, T=%d, %d seeds\n', ...
    double(config.gamma), T, numel(seeds));
for size_index = 1:size(dimension_sets, 1)
    dimensions = dimension_sets(size_index, :);
    se_seed = double(config.se_seed) + size_index - 1;
    se_signature = make_signature(config, dimensions, se_seed, NaN);
    se_file = fullfile(checkpoint_dir, sprintf( ...
        'se_i%03d_%03d_%03d.mat', dimensions));
    [se, se_runtime_seconds(size_index), reused_se] = load_or_run_se( ...
        se_file, se_signature, dimensions, core, config, se_seed, ...
        reuse_checkpoints);
    raw.by_size{size_index}.se = se;
    raw.by_size{size_index}.amp = cell(numel(seeds), 1);
    fprintf(['  size=[%d %d %d], SE %.1fs%s; explicit tensor %.1f ', ...
        'million entries\n'], dimensions, se_runtime_seconds(size_index), ...
        reused_label(reused_se), prod(dimensions) / 1e6);

    for seed_index = 1:numel(seeds)
        seed = seeds(seed_index);
        signature = make_signature(config, dimensions, se_seed, seed);
        checkpoint_file = fullfile(checkpoint_dir, sprintf( ...
            'amp_i%03d_%03d_%03d_seed%06d.mat', dimensions, seed));
        [seed_result, reused_amp] = load_seed_checkpoint( ...
            checkpoint_file, signature, reuse_checkpoints);
        if ~reused_amp
            run_timer = tic;
            instance = iclrexp.make_instance(dimensions, core, ...
                config.nu, config.initialization, seed);
            amp = iclrexp.run_amp( ...
                instance, config.denoiser, T, 'mixed');
            [seed_result.pooled, seed_result.blocks, ...
                seed_result.reaction, seed_result.residual] = ...
                diagnose_seed(amp, instance, se, config, ...
                size_index, dimensions, seed);
            seed_result.pooled.runtime_seconds(:) = toc(run_timer);
            seed_result.amp = compact_amp(amp, instance, T);
            seed_result.signature = signature;
            save(checkpoint_file, 'seed_result', '-v7.3');
            clear amp instance;
        end
        pooled_parts{size_index, seed_index} = seed_result.pooled;
        block_parts{size_index, seed_index} = seed_result.blocks;
        reaction_parts{size_index, seed_index} = seed_result.reaction;
        residual_parts{size_index, seed_index} = seed_result.residual;
        raw.by_size{size_index}.amp{seed_index} = seed_result.amp;
        fprintf('    seed=%d complete in %.1fs%s\n', seed, ...
            seed_result.pooled.runtime_seconds, reused_label(reused_amp));
    end
end

pooled = vertcat(pooled_parts{:});
blocks = vertcat(block_parts{:});
reaction = vertcat(reaction_parts{:});
residual = vertcat(residual_parts{:});
summary = aggregate_pooled(pooled, dimension_sets);
se_runtime = table((1:size(dimension_sets, 1)).', ...
    dimension_sets(:, 1), dimension_sets(:, 2), dimension_sets(:, 3), ...
    prod(dimension_sets, 2).^(1 / 3), se_runtime_seconds, ...
    'VariableNames', {'size_index', 'i1', 'i2', 'i3', ...
    'geometric_size', 'runtime_seconds'});

writetable(pooled, fullfile(table_dir, ...
    ['large_strong_core_seed_', tag, '.csv']));
writetable(summary, fullfile(table_dir, ...
    ['large_strong_core_summary_', tag, '.csv']));
writetable(blocks, fullfile(table_dir, ...
    ['large_strong_core_blocks_', tag, '.csv']));
writetable(reaction, fullfile(table_dir, ...
    ['large_strong_core_reaction_', tag, '.csv']));
writetable(residual, fullfile(table_dir, ...
    ['large_strong_core_residual_', tag, '.csv']));
writetable(se_runtime, fullfile(table_dir, ...
    ['large_strong_core_se_runtime_', tag, '.csv']));

raw.dimension_sets = dimension_sets;
raw.seeds = seeds;
raw.gamma = double(config.gamma);
outputs.config = config;
outputs.pooled = pooled;
outputs.summary = summary;
outputs.blocks = blocks;
outputs.reaction = reaction;
outputs.residual = residual;
outputs.se_runtime = se_runtime;
outputs.raw = raw;
save(fullfile(raw_dir, ['large_strong_core_', tag, '.mat']), ...
    'outputs', 'config', 'config_path', '-v7.3');

fprintf('\nAggregate large-size diagnostics\n');
disp(summary);
fprintf('Tables and resumable checkpoints written under results/.\n');
end

function [se, runtime_seconds, reused] = load_or_run_se( ...
    file_path, signature, dimensions, core, config, se_seed, reuse)
reused = false;
if reuse && isfile(file_path)
    stored = load(file_path, 'se_checkpoint');
    if isfield(stored, 'se_checkpoint') ...
            && isfield(stored.se_checkpoint, 'signature') ...
            && strcmp(stored.se_checkpoint.signature, signature)
        se = stored.se_checkpoint.se;
        runtime_seconds = stored.se_checkpoint.runtime_seconds;
        reused = true;
        return;
    end
end
timer = tic;
se_full = iclrexp.run_se(dimensions, core, config.nu, ...
    config.initialization, config.denoiser, config.horizon, ...
    config.se_samples, se_seed, false);
runtime_seconds = toc(timer);
se = compact_se(se_full);
se_checkpoint.signature = signature;
se_checkpoint.se = se;
se_checkpoint.runtime_seconds = runtime_seconds;
save(file_path, 'se_checkpoint', '-v7.3');
end

function [seed_result, reused] = load_seed_checkpoint( ...
    file_path, signature, reuse)
seed_result = struct();
reused = false;
if ~reuse || ~isfile(file_path)
    return;
end
stored = load(file_path, 'seed_result');
if isfield(stored, 'seed_result') ...
        && isfield(stored.seed_result, 'signature') ...
        && strcmp(stored.seed_result.signature, signature)
    seed_result = stored.seed_result;
    reused = true;
end
end

function [pooled, blocks, reaction, residual_table] = diagnose_seed( ...
    amp, instance, se, config, size_index, dimensions, seed)
T = double(config.horizon);
tolerance = double(config.diagnostic_target_tolerance);
geometric_size = prod(dimensions)^(1 / 3);
block_count = 3 * (T + 1) * (T + 2) / 2;
reaction_count = 3 * (T + 1);
block_rows = repmat(block_template(), block_count, 1);
reaction_rows = repmat(reaction_template(), reaction_count, 1);
residual_rows = repmat(residual_template(), reaction_count, 1);
block_cursor = 0;
reaction_cursor = 0;

q_error_energy = 0;
q_target_energy = 0;
k_error_energy = 0;
k_target_energy = 0;
off_k_error_energy = 0;
off_k_target_energy = 0;
omega_error_energy = 0;
omega_target_energy = 0;
off_omega_error_energy = 0;
off_omega_target_energy = 0;
residual_component_energy = 0;
residual_component_count = 0;

for mode = 1:3
    mode_size = dimensions(mode);
    planted_covariance = instance.planted{mode}.' ...
        * instance.planted{mode} / mode_size;
    for t = 0:T
        for s = 0:t
            block_cursor = block_cursor + 1;
            empirical_q = amp.Q{mode, s + 1, t + 1};
            target_q = se.Q{mode, s + 1, t + 1};
            empirical_k = amp.residual{mode, s + 1}.' ...
                * amp.residual{mode, t + 1} / mode_size;
            target_k = se.K{mode, s + 1, t + 1};
            q_difference = empirical_q - target_q;
            k_difference = empirical_k - target_k;
            off_k_difference = offdiagonal(k_difference);
            off_k_target = offdiagonal(target_k);

            row = block_template();
            row = set_metadata(row, size_index, dimensions, ...
                geometric_size, seed, mode, t);
            row.history_time = s;
            row.q_error_fro = norm(q_difference, 'fro');
            row.q_target_fro = norm(target_q, 'fro');
            row.q_relative_error = row.q_error_fro ...
                / max(row.q_target_fro, eps);
            row.k_error_fro = norm(k_difference, 'fro');
            row.k_target_fro = norm(target_k, 'fro');
            row.k_relative_error = row.k_error_fro ...
                / max(row.k_target_fro, eps);
            row.offdiagonal_k_error_fro = norm(off_k_difference, 'fro');
            row.offdiagonal_k_target_fro = norm(off_k_target, 'fro');
            row.offdiagonal_k_relative_error = ...
                row.offdiagonal_k_error_fro ...
                / max(row.offdiagonal_k_target_fro, eps);
            row.k_target_near_zero = row.k_target_fro < tolerance;
            row.offdiagonal_k_target_near_zero = ...
                row.offdiagonal_k_target_fro < tolerance;
            row = set_matrix_fields(row, empirical_k, target_k, 'k');
            block_rows(block_cursor) = row;

            q_error_energy = q_error_energy + norm(q_difference, 'fro')^2;
            q_target_energy = q_target_energy + norm(target_q, 'fro')^2;
            k_error_energy = k_error_energy + norm(k_difference, 'fro')^2;
            k_target_energy = k_target_energy + norm(target_k, 'fro')^2;
            off_k_error_energy = off_k_error_energy ...
                + norm(off_k_difference, 'fro')^2;
            off_k_target_energy = off_k_target_energy ...
                + norm(off_k_target, 'fro')^2;
        end

        reaction_cursor = reaction_cursor + 1;
        empirical_omega = amp.Omega{mode, t + 1};
        target_omega = se.Omega{mode, t + 1};
        omega_difference = empirical_omega - target_omega;
        off_omega_difference = offdiagonal(omega_difference);
        off_omega_target = offdiagonal(target_omega);
        reaction_row = reaction_template();
        reaction_row = set_metadata(reaction_row, size_index, dimensions, ...
            geometric_size, seed, mode, t);
        reaction_row.omega_error_fro = norm(omega_difference, 'fro');
        reaction_row.omega_target_fro = norm(target_omega, 'fro');
        reaction_row.omega_relative_error = reaction_row.omega_error_fro ...
            / max(reaction_row.omega_target_fro, eps);
        reaction_row.offdiagonal_omega_error_fro = ...
            norm(off_omega_difference, 'fro');
        reaction_row.offdiagonal_omega_target_fro = ...
            norm(off_omega_target, 'fro');
        reaction_row.offdiagonal_omega_relative_error = ...
            reaction_row.offdiagonal_omega_error_fro ...
            / max(reaction_row.offdiagonal_omega_target_fro, eps);
        reaction_row.omega_target_near_zero = ...
            reaction_row.omega_target_fro < tolerance;
        reaction_row.offdiagonal_omega_target_near_zero = ...
            reaction_row.offdiagonal_omega_target_fro < tolerance;
        reaction_row = set_matrix_fields( ...
            reaction_row, empirical_omega, target_omega, 'omega');
        reaction_rows(reaction_cursor) = reaction_row;
        if t > 0
            omega_error_energy = omega_error_energy ...
                + norm(omega_difference, 'fro')^2;
            omega_target_energy = omega_target_energy ...
                + norm(target_omega, 'fro')^2;
            off_omega_error_energy = off_omega_error_energy ...
                + norm(off_omega_difference, 'fro')^2;
            off_omega_target_energy = off_omega_target_energy ...
                + norm(off_omega_target, 'fro')^2;
        end

        current_residual = amp.residual{mode, t + 1};
        target_current = se.K{mode, t + 1, t + 1};
        empirical_current = current_residual.' * current_residual / mode_size;
        planted_cross = instance.planted{mode}.' ...
            * current_residual / mode_size;
        mean_norm = norm(mean(current_residual, 1), 2);
        planted_norm = norm(planted_cross, 'fro');
        current_error = norm(empirical_current - target_current, 'fro');
        mean_denominator = sqrt(max(trace(target_current), eps));
        planted_denominator = sqrt(max(norm(planted_covariance, 'fro') ...
            * norm(target_current, 'fro'), eps));
        current_denominator = max(norm(target_current, 'fro'), eps);
        lag_error = 0;
        lag_denominator = 1;
        if t > 0
            empirical_lag = amp.residual{mode, t}.' ...
                * current_residual / mode_size;
            target_lag = se.K{mode, t, t + 1};
            target_previous = se.K{mode, t, t};
            lag_error = norm(empirical_lag - target_lag, 'fro');
            lag_denominator = sqrt(max(norm(target_previous, 'fro') ...
                * norm(target_current, 'fro'), eps));
        end
        normalized_components = [mean_norm / mean_denominator, ...
            planted_norm / planted_denominator, ...
            current_error / current_denominator, ...
            lag_error / lag_denominator];
        residual_row = residual_template();
        residual_row = set_metadata(residual_row, size_index, dimensions, ...
            geometric_size, seed, mode, t);
        residual_row.residual_mean_norm = mean_norm;
        residual_row.residual_mean_denominator = mean_denominator;
        residual_row.normalized_residual_mean = normalized_components(1);
        residual_row.residual_planted_cross_norm = planted_norm;
        residual_row.residual_planted_cross_denominator = planted_denominator;
        residual_row.normalized_residual_planted_cross = ...
            normalized_components(2);
        residual_row.residual_current_k_error = current_error;
        residual_row.residual_current_k_denominator = current_denominator;
        residual_row.normalized_residual_current_k = ...
            normalized_components(3);
        residual_row.residual_lag_k_error = lag_error;
        residual_row.residual_lag_k_denominator = lag_denominator;
        residual_row.normalized_residual_lag_k = normalized_components(4);
        residual_row.normalized_residual_moment_rms = ...
            sqrt(mean(normalized_components.^2));
        residual_rows(reaction_cursor) = residual_row;
        residual_component_energy = residual_component_energy ...
            + sum(normalized_components.^2);
        residual_component_count = residual_component_count ...
            + numel(normalized_components);
    end
end

for index = 1:numel(block_rows)
    block_rows(index).k_target_energy_fraction = ...
        block_rows(index).k_target_fro^2 / max(k_target_energy, eps);
    block_rows(index).offdiagonal_k_target_energy_fraction = ...
        block_rows(index).offdiagonal_k_target_fro^2 ...
        / max(off_k_target_energy, eps);
end
for index = 1:numel(reaction_rows)
    reaction_rows(index).omega_target_energy_fraction = ...
        reaction_rows(index).omega_target_fro^2 ...
        / max(omega_target_energy, eps);
    reaction_rows(index).offdiagonal_omega_target_energy_fraction = ...
        reaction_rows(index).offdiagonal_omega_target_fro^2 ...
        / max(off_omega_target_energy, eps);
end

blocks = struct2table(block_rows);
reaction = struct2table(reaction_rows);
residual_table = struct2table(residual_rows);
pooled_row = pooled_template();
pooled_row = set_metadata(pooled_row, size_index, dimensions, ...
    geometric_size, seed, 0, 0);
pooled_row.mode = NaN;
pooled_row.time = NaN;
pooled_row.q_history_pooled_relative_rms = sqrt( ...
    q_error_energy / max(q_target_energy, eps));
pooled_row.k_history_pooled_relative_rms = sqrt( ...
    k_error_energy / max(k_target_energy, eps));
pooled_row.omega_pooled_relative_rms = sqrt( ...
    omega_error_energy / max(omega_target_energy, eps));
pooled_row.offdiagonal_k_history_pooled_relative_rms = sqrt( ...
    off_k_error_energy / max(off_k_target_energy, eps));
pooled_row.offdiagonal_omega_pooled_relative_rms = sqrt( ...
    off_omega_error_energy / max(off_omega_target_energy, eps));
pooled_row.normalized_residual_moment_rms = sqrt( ...
    residual_component_energy / residual_component_count);
pooled_row.maximum_k_block_relative_error = max(blocks.k_relative_error);
pooled_row.maximum_omega_relative_error = max( ...
    reaction.omega_relative_error(reaction.time > 0));
pooled_row.k_near_zero_block_count = sum(blocks.k_target_near_zero);
pooled_row.omega_near_zero_count = sum( ...
    reaction.omega_target_near_zero & reaction.time > 0);
pooled = struct2table(pooled_row);
end

function summary = aggregate_pooled(pooled, dimension_sets)
metrics = {'q_history_pooled_relative_rms', ...
    'k_history_pooled_relative_rms', 'omega_pooled_relative_rms', ...
    'offdiagonal_k_history_pooled_relative_rms', ...
    'offdiagonal_omega_pooled_relative_rms', ...
    'normalized_residual_moment_rms'};
rows = repmat(aggregate_template(), size(dimension_sets, 1), 1);
for size_index = 1:size(dimension_sets, 1)
    selected = pooled.size_index == size_index;
    rows(size_index).size_index = size_index;
    rows(size_index).i1 = dimension_sets(size_index, 1);
    rows(size_index).i2 = dimension_sets(size_index, 2);
    rows(size_index).i3 = dimension_sets(size_index, 3);
    rows(size_index).geometric_size = prod( ...
        dimension_sets(size_index, :))^(1 / 3);
    rows(size_index).seed_count = sum(selected);
    for metric_index = 1:numel(metrics)
        metric = metrics{metric_index};
        values = pooled.(metric)(selected);
        rows(size_index).([metric, '_mean']) = mean(values);
        rows(size_index).([metric, '_standard_error']) = ...
            std(values, 0) / sqrt(numel(values));
    end
end
summary = struct2table(rows);
end

function row = set_metadata(row, size_index, dimensions, ...
    geometric_size, seed, mode, time)
row.size_index = size_index;
row.i1 = dimensions(1);
row.i2 = dimensions(2);
row.i3 = dimensions(3);
row.geometric_size = geometric_size;
row.seed = seed;
row.mode = mode;
row.time = time;
end

function row = set_matrix_fields(row, empirical, target, prefix)
for column = 1:2
    for matrix_row = 1:2
        empirical_name = sprintf('empirical_%s_%d%d', ...
            prefix, matrix_row, column);
        target_name = sprintf('se_%s_%d%d', ...
            prefix, matrix_row, column);
        row.(empirical_name) = empirical(matrix_row, column);
        row.(target_name) = target(matrix_row, column);
    end
end
end

function signature = make_signature(config, dimensions, se_seed, seed)
setting.dimensions = dimensions;
setting.nu = double(config.nu);
setting.gamma = double(config.gamma);
setting.horizon = double(config.horizon);
setting.se_samples = double(config.se_samples);
setting.se_seed = double(se_seed);
setting.seed = double(seed);
setting.initialization = config.initialization;
setting.denoiser = config.denoiser;
setting.diagnostic_target_tolerance = ...
    double(config.diagnostic_target_tolerance);
signature = jsonencode(setting);
end

function label = reused_label(reused)
if reused
    label = ' (checkpoint)';
else
    label = '';
end
end

function summary = compact_amp(amp, instance, horizon)
summary = rmfield(amp, {'X', 'B', 'residual'});
N = numel(instance.dimensions);
T = double(horizon);
summary.residual_mean = cell(N, T + 1);
summary.residual_planted_cross = cell(N, T + 1);
summary.residual_covariance = cell(N, T + 1, T + 1);
for mode = 1:N
    for t = 0:T
        current = amp.residual{mode, t + 1};
        summary.residual_mean{mode, t + 1} = mean(current, 1);
        summary.residual_planted_cross{mode, t + 1} = ...
            instance.planted{mode}.' * current / instance.dimensions(mode);
        for s = 0:T
            summary.residual_covariance{mode, s + 1, t + 1} = ...
                amp.residual{mode, s + 1}.' * current ...
                / instance.dimensions(mode);
        end
    end
end
summary.seed = instance.seed;
summary.dimensions = instance.dimensions;
end

function summary = compact_se(se)
summary = rmfield(se, {'A', 'X', 'U', 'B'});
end

function value = offdiagonal(matrix)
value = matrix - diag(diag(matrix));
end

function row = metadata_template()
row = struct('size_index', 0, 'i1', 0, 'i2', 0, 'i3', 0, ...
    'geometric_size', 0, 'seed', 0, 'mode', 0, 'time', 0);
end

function row = pooled_template()
row = metadata_template();
row.q_history_pooled_relative_rms = 0;
row.k_history_pooled_relative_rms = 0;
row.omega_pooled_relative_rms = 0;
row.offdiagonal_k_history_pooled_relative_rms = 0;
row.offdiagonal_omega_pooled_relative_rms = 0;
row.normalized_residual_moment_rms = 0;
row.maximum_k_block_relative_error = 0;
row.maximum_omega_relative_error = 0;
row.k_near_zero_block_count = 0;
row.omega_near_zero_count = 0;
row.runtime_seconds = 0;
end

function row = block_template()
row = metadata_template();
row.history_time = 0;
row.q_error_fro = 0;
row.q_target_fro = 0;
row.q_relative_error = 0;
row.k_error_fro = 0;
row.k_target_fro = 0;
row.k_relative_error = 0;
row.offdiagonal_k_error_fro = 0;
row.offdiagonal_k_target_fro = 0;
row.offdiagonal_k_relative_error = 0;
row.k_target_energy_fraction = 0;
row.offdiagonal_k_target_energy_fraction = 0;
row.k_target_near_zero = false;
row.offdiagonal_k_target_near_zero = false;
for prefix = {'empirical_k', 'se_k'}
    for matrix_row = 1:2
        for column = 1:2
            row.(sprintf('%s_%d%d', prefix{1}, matrix_row, column)) = 0;
        end
    end
end
end

function row = reaction_template()
row = metadata_template();
row.omega_error_fro = 0;
row.omega_target_fro = 0;
row.omega_relative_error = 0;
row.offdiagonal_omega_error_fro = 0;
row.offdiagonal_omega_target_fro = 0;
row.offdiagonal_omega_relative_error = 0;
row.omega_target_energy_fraction = 0;
row.offdiagonal_omega_target_energy_fraction = 0;
row.omega_target_near_zero = false;
row.offdiagonal_omega_target_near_zero = false;
for prefix = {'empirical_omega', 'se_omega'}
    for matrix_row = 1:2
        for column = 1:2
            row.(sprintf('%s_%d%d', prefix{1}, matrix_row, column)) = 0;
        end
    end
end
end

function row = residual_template()
row = metadata_template();
row.residual_mean_norm = 0;
row.residual_mean_denominator = 0;
row.normalized_residual_mean = 0;
row.residual_planted_cross_norm = 0;
row.residual_planted_cross_denominator = 0;
row.normalized_residual_planted_cross = 0;
row.residual_current_k_error = 0;
row.residual_current_k_denominator = 0;
row.normalized_residual_current_k = 0;
row.residual_lag_k_error = 0;
row.residual_lag_k_denominator = 0;
row.normalized_residual_lag_k = 0;
row.normalized_residual_moment_rms = 0;
end

function row = aggregate_template()
row = struct('size_index', 0, 'i1', 0, 'i2', 0, 'i3', 0, ...
    'geometric_size', 0, 'seed_count', 0);
metrics = {'q_history_pooled_relative_rms', ...
    'k_history_pooled_relative_rms', 'omega_pooled_relative_rms', ...
    'offdiagonal_k_history_pooled_relative_rms', ...
    'offdiagonal_omega_pooled_relative_rms', ...
    'normalized_residual_moment_rms'};
for index = 1:numel(metrics)
    row.([metrics{index}, '_mean']) = 0;
    row.([metrics{index}, '_standard_error']) = 0;
end
end

function validate_large_config(config)
required = {'name', 'dimension_sets', 'nu', 'gamma', 'horizon', ...
    'se_samples', 'se_seed', 'seeds', 'resume', ...
    'diagnostic_target_tolerance', 'initialization', 'denoiser'};
for index = 1:numel(required)
    if ~isfield(config, required{index})
        error('Missing large strong-core field: %s', required{index});
    end
end
dimension_sets = double(config.dimension_sets);
if size(dimension_sets, 2) ~= 3 || any(dimension_sets <= 0, 'all')
    error('dimension_sets must contain positive three-mode size rows.');
end
if double(config.gamma) ~= 1
    error('This diagnostic is reserved for the gamma=1 stress test.');
end
if double(config.horizon) < 1 ...
        || double(config.horizon) ~= floor(double(config.horizon))
    error('horizon must be a positive integer.');
end
if double(config.se_samples) < 1 || isempty(config.seeds) ...
        || any(double(config.seeds) ~= floor(double(config.seeds)))
    error('se_samples and seeds must define positive sample counts/runs.');
end
if double(config.nu) <= 0 || double(config.diagnostic_target_tolerance) <= 0
    error('nu and diagnostic_target_tolerance must be positive.');
end
end
