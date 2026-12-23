function outputs = run_amino_cpamp_vs_als(config_path)
%RUN_AMINO_CPAMP_VS_ALS Compare fixed-rank CP-AMP and CP-ALS on amino data.
%
% The complete measured fluorescence tensor is RMS-normalized, then iid
% Gaussian noise is added at configured SNRs. Both methods use rank three
% and paired deterministic initial factors. The experiment is a
% real-signal/synthetic-noise robustness test, not a state-evolution test.

if nargin < 1
    config_path = fullfile('configs', 'amino_cpamp_vs_als_shared_stop.json');
end

root_dir = iclrexp.repository_root();
code_dir = root_dir;
setup_dependencies(code_dir);
[config, source_config_path] = iclrexp.load_config(config_path);
validate_config(config);
portable_config_path = iclrexp.portable_config_path(source_config_path);
configure_threads(double(config.thread_count));

raw_dir = fullfile(root_dir, 'results', 'raw');
table_dir = fullfile(root_dir, 'results', 'tables');
log_dir = fullfile(root_dir, 'results', 'logs');
ensure_directory(raw_dir);
ensure_directory(table_dir);
ensure_directory(log_dir);

tag = char(config.name);
log_file = fullfile(log_dir, ['amino_cpamp_vs_als_', tag, '.log']);
diary(log_file);
diary_cleanup = onCleanup(@() diary('off'));

dataset = load_amino_dataset(code_dir, config.data);
fprintf('Amino fluorescence tensor: [%s], raw RMS %.6g\n', ...
    strjoin(string(dataset.dimensions), ' '), dataset.raw_rms);
fprintf('Rank=%d; SNRs=[%s] dB; paired runs=%d\n', ...
    config.rank, strjoin(string(config.snr_db), ' '), ...
    numel(config.noise_seeds));

[model_mismatch, model_mismatch_factors] = ...
    evaluate_model_mismatch(dataset, config);
model_mismatch_summary = summarize_model_mismatch(model_mismatch);
fprintf('Best clean rank-3 CP-ALS NRMSE across %d starts: %.6f\n', ...
    height(model_mismatch), model_mismatch_summary.best_clean_nrmse);

[seed_results, raw_factors, candidate_results, raw_candidate_factors, stop_traces] = ...
    evaluate_noisy_runs(dataset, config);
summary = summarize_methods(seed_results, double(config.snr_db(:)));
paired = summarize_pairs(seed_results, double(config.snr_db(:)));

writetable(seed_results, fullfile(table_dir, ...
    ['amino_seed_', tag, '.csv']));
writetable(candidate_results, fullfile(table_dir, ...
    ['amino_candidates_', tag, '.csv']));
writetable(summary, fullfile(table_dir, ...
    ['amino_summary_', tag, '.csv']));
writetable(paired, fullfile(table_dir, ...
    ['amino_paired_', tag, '.csv']));
writetable(model_mismatch, fullfile(table_dir, ...
    ['amino_model_mismatch_', tag, '.csv']));
writetable(model_mismatch_summary, fullfile(table_dir, ...
    ['amino_model_mismatch_summary_', tag, '.csv']));
copyfile(source_config_path, fullfile(raw_dir, ...
    ['config_amino_cpamp_vs_als_', tag, '.json']));

metadata.dataset = 'Amino acid fluorescence';
metadata.data_file = char(config.data.file);
metadata.dimensions = dataset.dimensions;
metadata.rank = double(config.rank);
metadata.raw_rms = dataset.raw_rms;
metadata.normalization = 'X0 = X / sqrt(mean(X(:).^2))';
metadata.noise_model = ...
    'Y = X0 + 10^(-SNR/20) Z, Z entries iid N(0,1)';
metadata.concentration_labels = cellstr(string(config.data.concentration_labels));
metadata.matlab_version = version;
metadata.computer = computer;
metadata.thread_count = double(config.thread_count);
metadata.runtime_label = 'single-process wall-clock time including initialization';
metadata.initialization_offsets = initialization_offsets(config);
metadata.selection_criterion = 'observed_tensor_nrmse';
metadata.all_candidate_runtimes_charged = true;
metadata.common_stopping = config.common_stopping;

raw.factors = raw_factors;
raw.candidate_factors = raw_candidate_factors;
raw.stopping_traces = stop_traces;
raw.model_mismatch_factors = model_mismatch_factors;
raw.noise_seeds = double(config.noise_seeds(:));
raw.initialization_seeds = double(config.initialization_seeds(:));
raw.model_mismatch_initialization_seeds = ...
    double(config.model_mismatch_initialization_seeds(:));

outputs.config = config;
outputs.config_path = portable_config_path;
outputs.metadata = metadata;
outputs.seed_results = seed_results;
outputs.candidate_results = candidate_results;
outputs.summary = summary;
outputs.paired = paired;
outputs.model_mismatch = model_mismatch;
outputs.model_mismatch_summary = model_mismatch_summary;
save(fullfile(raw_dir, ['amino_cpamp_vs_als_', tag, '.mat']), ...
    'outputs', 'raw', '-v7.3');

summarize_amino_results(tag);
fprintf('\nAggregate results\n');
disp(summary);
fprintf('Paired CP-AMP minus CP-ALS diagnostics\n');
disp(paired);
fprintf('Amino experiment complete: %s\n', tag);
end

function setup_dependencies(code_dir)
addpath(fullfile(code_dir, 'matlab', 'amino_support'), '-begin');
toolbox_dir = getenv('TENSOR_TOOLBOX_PATH');
if ~isempty(toolbox_dir)
    assert(isfolder(toolbox_dir), 'TENSOR_TOOLBOX_PATH is not a directory.');
    addpath(toolbox_dir, '-begin');
end
required = {'tensor', 'tenmat', 'ktensor', 'cp_als', 'mttkrp'};
for index = 1:numel(required)
    assert(~isempty(which(required{index})), ...
        'Install Tensor Toolbox and set TENSOR_TOOLBOX_PATH; see THIRD_PARTY.md.');
end
end

function configure_threads(thread_count)
thread_value = num2str(thread_count);
setenv('OMP_NUM_THREADS', thread_value);
setenv('MKL_NUM_THREADS', thread_value);
setenv('OPENBLAS_NUM_THREADS', thread_value);
setenv('VECLIB_MAXIMUM_THREADS', thread_value);
maxNumCompThreads(thread_count);
warning('off', 'MATLAB:nearlySingularMatrix');
warning('off', 'MATLAB:singularMatrix');
end

function ensure_directory(path_value)
if ~isfolder(path_value)
    mkdir(path_value);
end
end

function dataset = load_amino_dataset(code_dir, data_config)
data_path = fullfile(code_dir, char(data_config.file));
external_data = getenv('AMINO_DATA_PATH');
if ~isempty(external_data), data_path = external_data; end
if ~isfile(data_path)
    error('Amino data file is missing: %s', char(data_config.file));
end
payload = load(data_path);
required = {'X', 'y', 'DimX'};
for index = 1:numel(required)
    if ~isfield(payload, required{index})
        error('Amino MAT file does not contain %s.', required{index});
    end
end
dimensions = double(payload.DimX(:).');
expected = double(data_config.expected_dimensions(:).');
if ~isequal(dimensions, expected)
    error('Amino dimensions [%s] differ from configured [%s].', ...
        strjoin(string(dimensions), ' '), strjoin(string(expected), ' '));
end
clean_raw = reshape(double(payload.X), dimensions);
if ~all(isfinite(clean_raw), 'all')
    error('Amino fluorescence tensor contains non-finite values.');
end
concentrations = double(payload.y);
if size(concentrations, 1) ~= dimensions(1) ...
        && size(concentrations, 2) == dimensions(1)
    concentrations = concentrations.';
end
if ~isequal(size(concentrations), [dimensions(1), 3])
    error('Expected a %d-by-3 concentration matrix.', dimensions(1));
end
if any(vecnorm(concentrations - mean(concentrations, 1), 2, 1) <= eps)
    error('Every concentration column must have nonzero sample variance.');
end
raw_rms = sqrt(mean(clean_raw(:).^2));
if ~isfinite(raw_rms) || raw_rms <= 0
    error('Amino tensor has invalid RMS normalization.');
end
dataset.clean = clean_raw / raw_rms;
dataset.concentrations = concentrations;
dataset.dimensions = dimensions;
dataset.raw_rms = raw_rms;
end

function [table_out, saved_factors] = evaluate_model_mismatch(dataset, config)
seeds = double(config.model_mismatch_initialization_seeds(:));
rows = repmat(model_mismatch_template(), numel(seeds), 1);
saved_factors = cell(numel(seeds), 1);
clean_tensor = tensor(dataset.clean);
for index = 1:numel(seeds)
    seed = seeds(index);
    [~, als_initial, init_info] = paired_initialization( ...
        dataset.clean, double(config.rank), seed);
    row = model_mismatch_template();
    row.initialization_seed = seed;
    row.initial_clean_nrmse = relative_error( ...
        double(ktensor(als_initial)), dataset.clean);
    timer = tic;
    try
        [model, ~, algorithm_output] = cp_als(clean_tensor, ...
            double(config.rank), 'init', als_initial, ...
            'maxiters', double(config.als.max_iters), ...
            'tol', double(config.als.tol), 'printitn', 0);
        factors = absorb_ktensor_weights(model);
        estimate = double(model);
        factor_metrics = match_sample_factors( ...
            factors{1}, dataset.concentrations);
        row.status = "ok";
        row.iterations = algorithm_output.iters;
        row.converged = algorithm_output.iters ...
            < double(config.als.max_iters);
        row.clean_nrmse = relative_error(estimate, dataset.clean);
        row.mean_abs_concentration_correlation = ...
            factor_metrics.mean_abs_correlation;
        row.minimum_abs_concentration_correlation = ...
            factor_metrics.minimum_abs_correlation;
        row.concentration_scaled_nrmse = ...
            factor_metrics.mean_scaled_nrmse;
        row.initial_factor_checksum = init_info.data_checksum;
        saved_factors{index} = factors;
    catch exception
        row.status = "failed";
        row.error_identifier = string(exception.identifier);
        fprintf('  Clean ALS seed=%d failed: %s\n', seed, exception.message);
    end
    row.runtime_seconds = toc(timer);
    rows(index) = row;
    fprintf('  Clean rank-3 ALS seed=%d NRMSE=%.5f (%d iterations)\n', ...
        seed, row.clean_nrmse, row.iterations);
end
table_out = struct2table(rows);
end

function summary = summarize_model_mismatch(results)
valid = results.status == "ok" & isfinite(results.clean_nrmse);
row.n_starts = height(results);
row.n_success = nnz(valid);
if any(valid)
    values = results.clean_nrmse(valid);
    row.best_clean_nrmse = min(values);
    row.median_clean_nrmse = median(values);
    row.mean_clean_nrmse = mean(values);
    row.std_clean_nrmse = std(values);
else
    row.best_clean_nrmse = NaN;
    row.median_clean_nrmse = NaN;
    row.mean_clean_nrmse = NaN;
    row.std_clean_nrmse = NaN;
end
summary = struct2table(row);
end

function [table_out, saved_factors, candidate_table, candidate_factors, stop_traces] = ...
        evaluate_noisy_runs(dataset, config)
snrs = double(config.snr_db(:));
noise_seeds = double(config.noise_seeds(:));
initialization_seeds = double(config.initialization_seeds(:));
offsets = initialization_offsets(config);
method_count = 2;
start_count = numel(offsets);
run_count = numel(snrs) * numel(noise_seeds) * method_count;
candidate_count = run_count * start_count;
rows = repmat(result_template(), run_count, 1);
candidate_rows = repmat(result_template(), candidate_count, 1);
saved_factors = cell(numel(snrs), numel(noise_seeds), method_count);
candidate_factors = cell(numel(snrs), numel(noise_seeds), ...
    method_count, start_count);
stop_traces = cell(numel(snrs), numel(noise_seeds), method_count, start_count);
cursor = 0;
candidate_cursor = 0;

for snr_index = 1:numel(snrs)
    snr_db = snrs(snr_index);
    noise_standard_deviation = 10^(-snr_db / 20);
    for replicate = 1:numel(noise_seeds)
        noise_seed = noise_seeds(replicate);
        base_initialization_seed = initialization_seeds(replicate);
        rng(noise_seed, 'twister');
        noise = randn(dataset.dimensions);
        noisy = dataset.clean + noise_standard_deviation * noise;
        realized_snr_db = 20 * log10(norm(dataset.clean(:)) ...
            / norm(noise_standard_deviation * noise(:)));
        amp_candidates = repmat(result_template(), start_count, 1);
        als_candidates = repmat(result_template(), start_count, 1);
        amp_factor_candidates = cell(start_count, 1);
        als_factor_candidates = cell(start_count, 1);
        candidate_block_start = candidate_cursor + 1;

        for start_index = 1:start_count
            initialization_seed = base_initialization_seed ...
                + offsets(start_index);
            [~, als_initial, init_info] = paired_initialization( ...
                noisy, double(config.rank), initialization_seed);
            initial_noisy_nrmse = relative_error( ...
                double(ktensor(als_initial)), noisy);

            [amp_row, amp_factors, amp_trace] = run_amp( ...
                noisy, dataset, config, snr_db, realized_snr_db, ...
                noise_standard_deviation, replicate, noise_seed, ...
                initialization_seed, initial_noisy_nrmse, init_info);
            amp_row = annotate_candidate(amp_row, ...
                base_initialization_seed, start_index, start_count, ...
                offsets(start_index));
            amp_candidates(start_index) = amp_row;
            amp_factor_candidates{start_index} = amp_factors;

            [als_row, als_factors, als_trace] = run_als( ...
                noisy, als_initial, dataset, config, snr_db, ...
                realized_snr_db, noise_standard_deviation, replicate, ...
                noise_seed, initialization_seed, initial_noisy_nrmse, ...
                init_info);
            als_row = annotate_candidate(als_row, ...
                base_initialization_seed, start_index, start_count, ...
                offsets(start_index));
            als_candidates(start_index) = als_row;
            als_factor_candidates{start_index} = als_factors;
            stop_traces{snr_index, replicate, 1, start_index} = amp_trace;
            stop_traces{snr_index, replicate, 2, start_index} = als_trace;

            candidate_cursor = candidate_cursor + 1;
            candidate_rows(candidate_cursor) = amp_row;
            candidate_factors{snr_index, replicate, 1, start_index} = ...
                amp_factors;
            candidate_cursor = candidate_cursor + 1;
            candidate_rows(candidate_cursor) = als_row;
            candidate_factors{snr_index, replicate, 2, start_index} = ...
                als_factors;
        end

        [amp_row, amp_factors] = select_candidate( ...
            amp_candidates, amp_factor_candidates);
        [als_row, als_factors] = select_candidate( ...
            als_candidates, als_factor_candidates);
        amp_candidate_position = candidate_block_start ...
            + 2 * (amp_row.selected_start_index - 1);
        als_candidate_position = candidate_block_start ...
            + 2 * (als_row.selected_start_index - 1) + 1;
        candidate_rows(amp_candidate_position).selected = true;
        candidate_rows(amp_candidate_position).selected_start_index = ...
            amp_row.selected_start_index;
        candidate_rows(als_candidate_position).selected = true;
        candidate_rows(als_candidate_position).selected_start_index = ...
            als_row.selected_start_index;
        cursor = cursor + 1;
        rows(cursor) = amp_row;
        saved_factors{snr_index, replicate, 1} = amp_factors;
        cursor = cursor + 1;
        rows(cursor) = als_row;
        saved_factors{snr_index, replicate, 2} = als_factors;

        fprintf(['  SNR=%g dB replicate=%02d: AMP %.5f (start %d), ', ...
            'ALS %.5f (start %d) clean NRMSE\n'], snr_db, replicate, ...
            amp_row.clean_nrmse, amp_row.selected_start_index, ...
            als_row.clean_nrmse, als_row.selected_start_index);
    end
end
table_out = struct2table(rows(1:cursor));
candidate_table = struct2table(candidate_rows(1:candidate_cursor));
end

function row = annotate_candidate(row, base_seed, start_index, ...
        start_count, seed_offset)
row.base_initialization_seed = base_seed;
row.start_index = start_index;
row.n_starts = start_count;
row.seed_offset = seed_offset;
row.selected = false;
row.selection_criterion = "observed_tensor_nrmse";
row.selected_start_index = NaN;
row.selected_runtime_seconds = NaN;
row.selected_iterations = NaN;
row.total_runtime_seconds = NaN;
row.total_algorithm_runtime_seconds = NaN;
row.total_iterations = NaN;
end

function [selected, factors] = select_candidate(candidates, factor_candidates)
statuses = [candidates.status].';
noisy_nrmse = [candidates.noisy_nrmse].';
valid = statuses == "ok" & isfinite(noisy_nrmse);
valid_indices = find(valid);
if isempty(valid_indices)
    selected_index = 1;
else
    [~, local_index] = min(noisy_nrmse(valid_indices));
    selected_index = valid_indices(local_index);
end
selected = candidates(selected_index);
factors = factor_candidates{selected_index};
selected.selected = true;
selected.selected_start_index = selected_index;
selected.selected_runtime_seconds = selected.runtime_seconds;
selected.selected_iterations = selected.iterations;
selected.total_runtime_seconds = sum([candidates.runtime_seconds], ...
    'omitnan');
selected.total_algorithm_runtime_seconds = ...
    sum([candidates.algorithm_runtime_seconds], 'omitnan');
selected.total_iterations = sum([candidates.iterations], 'omitnan');
selected.runtime_seconds = selected.total_runtime_seconds;
selected.algorithm_runtime_seconds = ...
    selected.total_algorithm_runtime_seconds;
selected.iterations = selected.selected_iterations;
selected.n_starts = numel(candidates);
end

function [row, factors, stop_trace] = run_amp(noisy, dataset, config, snr_db, ...
        realized_snr_db, noise_standard_deviation, replicate, noise_seed, ...
        initialization_seed, initial_noisy_nrmse, init_info)
row = common_result_row("CP-AMP", snr_db, realized_snr_db, ...
    noise_standard_deviation, replicate, noise_seed, initialization_seed, ...
    initial_noisy_nrmse, init_info);
factors = {};
stop_trace = [];
options.initial_rank = double(config.rank);
options.max_iters = double(config.amp.max_iters);
options.min_iters = double(config.amp.min_iters);
options.tol_sq = double(config.amp.tol_sq);
options.init = 'rand';
options.seed = initialization_seed;
options.learn_rank = false;
options.learn_noise = false;
options.learn_prior = logical(config.amp.learn_prior);
options.known_noise_variance = noise_standard_deviation^2;
options.prior_variance = double(config.amp.prior_variance);
options.onsager_mode = 'full';
options.onsager_start_iter = double(config.amp.onsager_start_iter);
options.truth_factors = {};
options.verbose = logical(config.amp.verbose);
options.stopping_floor = config.common_stopping.denominator_floor;
timer = tic;
try
    algorithm_output = run_cp_ramp_complete(noisy, options);
    row.runtime_seconds = toc(timer);
    factors = algorithm_output.factors;
    if algorithm_output.status ~= "ok" ...
            || ~all(isfinite(algorithm_output.tensor), 'all')
        row.status = "failed";
        row.error_identifier = "CPAMP:NonfiniteOrFailed";
        return;
    end
    row.status = "ok";
    row.converged = algorithm_output.converged;
    row.iterations = algorithm_output.iterations;
    row.algorithm_runtime_seconds = algorithm_output.algorithm_runtime;
    row.estimated_noise_variance = ...
        algorithm_output.estimated_noise_variance;
    [row, stop_trace] = verify_stopping(row, algorithm_output, ...
        algorithm_output.tensor, config.common_stopping);
    row = add_fit_metrics(row, algorithm_output.tensor, factors, ...
        dataset.clean, noisy, dataset.concentrations);
catch exception
    row.runtime_seconds = toc(timer);
    row.status = "failed";
    row.error_identifier = string(exception.identifier);
    fprintf('  CP-AMP failed at SNR=%g replicate=%d: %s\n', ...
        snr_db, replicate, exception.message);
end
end

function [row, factors, stop_trace] = run_als(noisy, initial_factors, dataset, ...
        config, snr_db, realized_snr_db, noise_standard_deviation, ...
        replicate, noise_seed, initialization_seed, initial_noisy_nrmse, ...
        init_info)
row = common_result_row("CP-ALS", snr_db, realized_snr_db, ...
    noise_standard_deviation, replicate, noise_seed, initialization_seed, ...
    initial_noisy_nrmse, init_info);
factors = {};
stop_trace = [];
timer = tic;
try
    [model, algorithm_output] = iclrexp.cp_als_shared_stop(tensor(noisy), ...
        double(config.rank), initial_factors, config.common_stopping);
    factors = absorb_ktensor_weights(model);
    estimate = double(model);
    row.runtime_seconds = toc(timer);
    if ~all(isfinite(estimate), 'all')
        row.status = "failed";
        row.error_identifier = "CPALS:Nonfinite";
        return;
    end
    row.status = "ok";
    row.converged = algorithm_output.converged;
    row.iterations = algorithm_output.iters;
    row.algorithm_runtime_seconds = row.runtime_seconds;
    [row, stop_trace] = verify_stopping(row, algorithm_output, ...
        estimate, config.common_stopping);
    row = add_fit_metrics(row, estimate, factors, dataset.clean, noisy, ...
        dataset.concentrations);
catch exception
    row.runtime_seconds = toc(timer);
    row.status = "failed";
    row.error_identifier = string(exception.identifier);
    fprintf('  CP-ALS failed at SNR=%g replicate=%d: %s\n', ...
        snr_db, replicate, exception.message);
end
end

function [row, trace] = verify_stopping(row, algorithm_output, estimate, stopping)
trace = algorithm_output.relative_change_sq_history;
eligible = find((1:numel(trace))' >= stopping.min_iters ...
    & trace <= stopping.tol_sq, 1);
if row.converged
    assert(isequal(eligible, numel(trace)), 'Stop was not the first eligible crossing.');
else
    assert(isempty(eligible) && numel(trace) == stopping.max_iters, ...
        'A nonconverged run did not reach its iteration limit.');
end
previous = double(ktensor(algorithm_output.previous_factors));
dense_change = sum((estimate(:) - previous(:)).^2) ...
    / (sum(previous(:).^2) + stopping.denominator_floor);
assert(abs(dense_change - trace(end)) < 2e-12 * max(1, dense_change), ...
    'CP-Gram stopping value disagrees with dense reconstruction difference.');
row.stopping_value = trace(end);
row.dense_stopping_value = dense_change;
row.stop_verified = true;
end

function row = add_fit_metrics(row, estimate, factors, clean, noisy, ...
        concentrations)
row.clean_nrmse = relative_error(estimate, clean);
row.noisy_nrmse = relative_error(estimate, noisy);
factor_metrics = match_sample_factors(factors{1}, concentrations);
row.mean_abs_concentration_correlation = ...
    factor_metrics.mean_abs_correlation;
row.minimum_abs_concentration_correlation = ...
    factor_metrics.minimum_abs_correlation;
row.corr_trp = factor_metrics.absolute_correlations(1);
row.corr_tyr = factor_metrics.absolute_correlations(2);
row.corr_phe = factor_metrics.absolute_correlations(3);
row.concentration_scaled_nrmse = factor_metrics.mean_scaled_nrmse;
row.component_permutation = factor_metrics.permutation_string;
end

function value = relative_error(estimate, target)
value = norm(estimate(:) - target(:)) / max(norm(target(:)), eps);
end

function [amp_factors, data_factors, info] = paired_initialization( ...
        data, rank_value, seed)
% Reproduce lines 27--90 of run_cp_ramp_complete without changing it.
dimensions = size(data);
order = ndims(data);
n_entries = numel(data);
dscale = sqrt(norm(data(:)) / n_entries);
if ~isfinite(dscale) || dscale <= eps
    dscale = 1;
end
scaled_data = data / dscale;
rng(seed, 'twister');
amp_factors = cell(order, 1);
for mode = 1:order
    amp_factors{mode} = randn(dimensions(mode), rank_value);
end
initial_power = cp_inner_product(amp_factors, amp_factors) ...
    / prod(dimensions);
if initial_power > 0
    factor_scale = (mean(scaled_data(:).^2) / initial_power) ...
        ^ (1 / (2 * order));
    for mode = 1:order
        amp_factors{mode} = factor_scale * amp_factors{mode};
    end
else
    factor_scale = 1;
end
data_factors = amp_factors;
data_factors{1} = dscale * data_factors{1};
info.dscale = dscale;
info.factor_scale = factor_scale;
info.amp_checksum = factor_checksum(amp_factors);
info.data_checksum = factor_checksum(data_factors);
end

function value = factor_checksum(factors)
value = 0;
offset = 0;
for mode = 1:numel(factors)
    entries = factors{mode}(:);
    weights = (offset + (1:numel(entries))).';
    value = value + sum(entries .* weights);
    offset = offset + numel(entries);
end
end

function factors = absorb_ktensor_weights(model)
factors = model.U;
factors{1} = factors{1} * diag(model.lambda);
end

function metrics = match_sample_factors(estimated, concentrations)
rank_value = size(concentrations, 2);
if size(estimated, 2) ~= rank_value
    error('Estimated sample factor has rank %d, expected %d.', ...
        size(estimated, 2), rank_value);
end
correlations = nan(rank_value, rank_value);
for estimated_index = 1:rank_value
    for truth_index = 1:rank_value
        correlations(estimated_index, truth_index) = ...
            scalar_correlation(estimated(:, estimated_index), ...
            concentrations(:, truth_index));
    end
end
candidates = perms(1:rank_value);
candidate_scores = nan(size(candidates, 1), 1);
for candidate_index = 1:size(candidates, 1)
    assigned = nan(1, rank_value);
    for truth_index = 1:rank_value
        assigned(truth_index) = abs(correlations( ...
            candidates(candidate_index, truth_index), truth_index));
    end
    candidate_scores(candidate_index) = mean(assigned);
end
[~, best_index] = max(candidate_scores);
permutation = candidates(best_index, :);
signed_correlations = nan(1, rank_value);
scaled_nrmse = nan(1, rank_value);
for truth_index = 1:rank_value
    component = estimated(:, permutation(truth_index));
    target = concentrations(:, truth_index);
    signed_correlations(truth_index) = ...
        correlations(permutation(truth_index), truth_index);
    denominator = component.' * component;
    if denominator > eps
        scale = (component.' * target) / denominator;
        scaled_nrmse(truth_index) = norm(scale * component - target) ...
            / max(norm(target), eps);
    else
        scaled_nrmse(truth_index) = 1;
    end
end
metrics.absolute_correlations = abs(signed_correlations);
metrics.mean_abs_correlation = mean(metrics.absolute_correlations);
metrics.minimum_abs_correlation = min(metrics.absolute_correlations);
metrics.mean_scaled_nrmse = mean(scaled_nrmse);
metrics.permutation = permutation;
metrics.permutation_string = strjoin(string(permutation), '-');
end

function value = scalar_correlation(left, right)
left = left(:) - mean(left(:));
right = right(:) - mean(right(:));
denominator = norm(left) * norm(right);
if denominator <= eps
    % A constant recovered component carries no concentration information.
    value = 0;
else
    value = (left.' * right) / denominator;
end
end

function summary = summarize_methods(results, snrs)
methods = ["CP-AMP", "CP-ALS"];
rows = repmat(summary_template(), numel(snrs) * numel(methods), 1);
cursor = 0;
for snr_index = 1:numel(snrs)
    for method_index = 1:numel(methods)
        cursor = cursor + 1;
        selected = results.snr_db == snrs(snr_index) ...
            & results.method == methods(method_index);
        subset = results(selected, :);
        valid = subset.status == "ok" & isfinite(subset.clean_nrmse);
        row = summary_template();
        row.snr_db = snrs(snr_index);
        row.method = methods(method_index);
        row.n_total = height(subset);
        row.n_success = nnz(valid);
        row.convergence_rate = mean(double(subset.converged(valid)));
        row = add_summary_stats(row, 'clean_nrmse', ...
            subset.clean_nrmse(valid));
        row = add_summary_stats(row, 'noisy_nrmse', ...
            subset.noisy_nrmse(valid));
        row = add_summary_stats(row, 'mean_abs_correlation', ...
            subset.mean_abs_concentration_correlation(valid));
        row = add_summary_stats(row, 'concentration_scaled_nrmse', ...
            subset.concentration_scaled_nrmse(valid));
        row = add_summary_stats(row, 'runtime_seconds', ...
            subset.runtime_seconds(valid));
        row = add_summary_stats(row, 'iterations', ...
            subset.iterations(valid));
        rows(cursor) = row;
    end
end
summary = struct2table(rows(1:cursor));
end

function row = add_summary_stats(row, prefix, values)
values = values(isfinite(values));
if isempty(values)
    mean_value = NaN;
    median_value = NaN;
    std_value = NaN;
    se_value = NaN;
else
    mean_value = mean(values);
    median_value = median(values);
    std_value = std(values);
    se_value = std_value / sqrt(numel(values));
end
row.([prefix, '_mean']) = mean_value;
row.([prefix, '_median']) = median_value;
row.([prefix, '_std']) = std_value;
row.([prefix, '_se']) = se_value;
end

function paired = summarize_pairs(results, snrs)
rows = repmat(paired_template(), numel(snrs), 1);
for snr_index = 1:numel(snrs)
    snr_db = snrs(snr_index);
    amp = sortrows(results(results.snr_db == snr_db ...
        & results.method == "CP-AMP", :), 'replicate');
    als = sortrows(results(results.snr_db == snr_db ...
        & results.method == "CP-ALS", :), 'replicate');
    if height(amp) ~= height(als) ...
            || ~isequal(amp.noise_seed, als.noise_seed) ...
            || ~isequal(amp.base_initialization_seed, ...
            als.base_initialization_seed)
        error('Paired result keys do not agree at SNR %g.', snr_db);
    end
    valid = amp.status == "ok" & als.status == "ok" ...
        & isfinite(amp.clean_nrmse) & isfinite(als.clean_nrmse);
    row = paired_template();
    row.snr_db = snr_db;
    row.n_pairs = nnz(valid);
    if any(valid)
        nrmse_difference = amp.clean_nrmse(valid) ...
            - als.clean_nrmse(valid);
        correlation_difference = ...
            amp.mean_abs_concentration_correlation(valid) ...
            - als.mean_abs_concentration_correlation(valid);
        runtime_ratio = amp.runtime_seconds(valid) ...
            ./ als.runtime_seconds(valid);
        row.amp_minus_als_clean_nrmse_mean = mean(nrmse_difference);
        row.amp_minus_als_clean_nrmse_se = ...
            std(nrmse_difference) / sqrt(nnz(valid));
        row.amp_clean_nrmse_win_rate = mean(nrmse_difference < 0);
        row.amp_minus_als_correlation_mean = mean(correlation_difference);
        row.amp_minus_als_correlation_se = ...
            std(correlation_difference) / sqrt(nnz(valid));
        row.amp_correlation_win_rate = mean(correlation_difference > 0);
        row.amp_to_als_runtime_ratio_median = median(runtime_ratio);
    end
    rows(snr_index) = row;
end
paired = struct2table(rows);
end

function row = common_result_row(method, snr_db, realized_snr_db, ...
        noise_standard_deviation, replicate, noise_seed, initialization_seed, ...
        initial_noisy_nrmse, init_info)
row = result_template();
row.method = method;
row.snr_db = snr_db;
row.realized_snr_db = realized_snr_db;
row.noise_standard_deviation = noise_standard_deviation;
row.noise_variance = noise_standard_deviation^2;
row.replicate = replicate;
row.noise_seed = noise_seed;
row.base_initialization_seed = initialization_seed;
row.initialization_seed = initialization_seed;
row.start_index = 1;
row.n_starts = 1;
row.seed_offset = 0;
row.selected = true;
row.selection_criterion = "observed_tensor_nrmse";
row.selected_start_index = 1;
row.initial_noisy_nrmse = initial_noisy_nrmse;
row.initial_factor_checksum = init_info.data_checksum;
end

function row = result_template()
row.method = "";
row.snr_db = NaN;
row.realized_snr_db = NaN;
row.noise_standard_deviation = NaN;
row.noise_variance = NaN;
row.replicate = NaN;
row.noise_seed = NaN;
row.base_initialization_seed = NaN;
row.initialization_seed = NaN;
row.start_index = NaN;
row.n_starts = NaN;
row.seed_offset = NaN;
row.selected = false;
row.selection_criterion = "";
row.selected_start_index = NaN;
row.status = "not_run";
row.error_identifier = "";
row.converged = false;
row.iterations = NaN;
row.stopping_value = NaN;
row.dense_stopping_value = NaN;
row.stop_verified = false;
row.runtime_seconds = NaN;
row.algorithm_runtime_seconds = NaN;
row.selected_runtime_seconds = NaN;
row.total_runtime_seconds = NaN;
row.total_algorithm_runtime_seconds = NaN;
row.estimated_noise_variance = NaN;
row.selected_iterations = NaN;
row.total_iterations = NaN;
row.initial_noisy_nrmse = NaN;
row.initial_factor_checksum = NaN;
row.clean_nrmse = NaN;
row.noisy_nrmse = NaN;
row.mean_abs_concentration_correlation = NaN;
row.minimum_abs_concentration_correlation = NaN;
row.corr_trp = NaN;
row.corr_tyr = NaN;
row.corr_phe = NaN;
row.concentration_scaled_nrmse = NaN;
row.component_permutation = "";
end

function row = model_mismatch_template()
row.initialization_seed = NaN;
row.status = "not_run";
row.error_identifier = "";
row.converged = false;
row.iterations = NaN;
row.runtime_seconds = NaN;
row.initial_clean_nrmse = NaN;
row.clean_nrmse = NaN;
row.mean_abs_concentration_correlation = NaN;
row.minimum_abs_concentration_correlation = NaN;
row.concentration_scaled_nrmse = NaN;
row.initial_factor_checksum = NaN;
end

function row = summary_template()
row.snr_db = NaN;
row.method = "";
row.n_total = NaN;
row.n_success = NaN;
row.convergence_rate = NaN;
prefixes = {'clean_nrmse', 'noisy_nrmse', 'mean_abs_correlation', ...
    'concentration_scaled_nrmse', 'runtime_seconds', 'iterations'};
suffixes = {'mean', 'median', 'std', 'se'};
for prefix_index = 1:numel(prefixes)
    for suffix_index = 1:numel(suffixes)
        row.([prefixes{prefix_index}, '_', suffixes{suffix_index}]) = NaN;
    end
end
end

function row = paired_template()
row.snr_db = NaN;
row.n_pairs = NaN;
row.amp_minus_als_clean_nrmse_mean = NaN;
row.amp_minus_als_clean_nrmse_se = NaN;
row.amp_clean_nrmse_win_rate = NaN;
row.amp_minus_als_correlation_mean = NaN;
row.amp_minus_als_correlation_se = NaN;
row.amp_correlation_win_rate = NaN;
row.amp_to_als_runtime_ratio_median = NaN;
end

function offsets = initialization_offsets(config)
if isfield(config, 'initialization_offsets')
    offsets = double(config.initialization_offsets(:).');
else
    offsets = 0;
end
end

function validate_config(config)
required = {'name', 'data', 'rank', 'snr_db', 'noise_seeds', ...
    'initialization_seeds', 'model_mismatch_initialization_seeds', ...
    'thread_count', 'amp', 'als'};
for index = 1:numel(required)
    if ~isfield(config, required{index})
        error('Amino config is missing %s.', required{index});
    end
end
if double(config.rank) ~= 3
    error('This amino protocol fixes rank at R=3.');
end
if numel(config.noise_seeds) ~= numel(config.initialization_seeds)
    error('Noise and initialization seed lists must have equal length.');
end
if isempty(config.noise_seeds) || isempty(config.snr_db)
    error('At least one SNR and one paired seed are required.');
end
if any(~isfinite(double(config.snr_db(:))))
    error('Configured SNRs must be finite.');
end
noise_seeds = double(config.noise_seeds(:));
base_seeds = double(config.initialization_seeds(:));
if numel(unique(noise_seeds)) ~= numel(noise_seeds) ...
        || numel(unique(base_seeds)) ~= numel(base_seeds)
    error('Noise and base initialization seeds must be unique.');
end
offsets = initialization_offsets(config);
if isempty(offsets) || offsets(1) ~= 0 ...
        || any(~isfinite(offsets)) || any(offsets < 0) ...
        || any(offsets ~= floor(offsets)) ...
        || numel(unique(offsets)) ~= numel(offsets)
    error(['initialization_offsets must be distinct nonnegative integers ', ...
        'starting with zero.']);
end
effective_seeds = base_seeds + offsets;
if numel(unique(effective_seeds(:))) ~= numel(effective_seeds)
    error('Effective initialization seeds must be unique across all runs.');
end
if numel(offsets) ~= 2 || isfield(config, 'exclusion')
    error('The reported protocol requires two starts and no seed exclusions.');
end
if ~isfield(config, 'selection') ...
        || ~strcmp(char(config.selection.criterion), 'observed_tensor_nrmse') ...
        || ~logical(config.selection.charge_all_starts_to_runtime) ...
        || logical(config.selection.allow_seed_exclusion)
    error('The reported start-selection and runtime policy must be retained.');
end
if double(config.thread_count) < 1 ...
        || double(config.thread_count) ~= floor(double(config.thread_count))
    error('thread_count must be a positive integer.');
end
if double(config.amp.max_iters) < double(config.amp.min_iters)
    error('AMP max_iters must be at least min_iters.');
end
if double(config.als.max_iters) < 1 || double(config.als.tol) <= 0
    error('ALS iteration settings are invalid.');
end
assert(isfield(config, 'common_stopping'), 'The reported experiment requires common stopping.');
stopping = config.common_stopping;
assert(strcmp(stopping.rule, 'relative_squared_reconstruction_change'));
assert(stopping.min_iters == config.amp.min_iters);
assert(stopping.max_iters == config.amp.max_iters);
assert(stopping.max_iters == config.als.max_iters);
assert(stopping.tol_sq == config.amp.tol_sq);
assert(stopping.denominator_floor > 0);
end
