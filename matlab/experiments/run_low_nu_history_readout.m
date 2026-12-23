function result = run_low_nu_history_readout(stage)
%RUN_LOW_NU_HISTORY_READOUT Noise sensitivity with a fixed base-map ID.
% AMP is run once per realization. No readout feeds into the base recursion.
if nargin < 1
    stage = 'all';
end
assert(ismember(string(stage), ["all", "fit", "evaluate"]), 'Unknown stage.');
root = iclrexp.repository_root();
work = fullfile(root, 'results', 'low_nu_history_readout');
if ~isfolder(work)
    mkdir(work);
end
plan = struct('version', 1, 'horizon', 3, 'noises', [0.5, 0.2, 0.1, 0.05], ...
    'base_map_ids', [11, 11, 11, 11], 'gamma', 0.7, 'channel_dimensions', [2, 2, 2], ...
    'dimensions', [48, 60, 72; 72, 90, 108; 120, 150, 180], ...
    'mix', [0.6, 0.2; -0.15, 0.4], 'initial_noise_scale', 0.5, ...
    'ridges', [0.001, 0.01, 0.1, 1], 'fit_rows', 100000, ...
    'score_rows', 65536, 'reference_rows', 120000, ...
    'fit_seeds', [62001, 62002, 62003, 62004], ...
    'score_seeds', [62101, 62102; 62103, 62104; 62105, 62106; 62107, 62108], ...
    'reference_seeds', [62201, 62202; 62203, 62204; 62205, 62206; 62207, 62208], ...
    'finite_seeds', 62301:62330, ...
    'maximum_reference_gap', 0.02);
freeze_json(fullfile(work, 'configuration.json'), plan);
old_rng = rng;
restore_rng = onCleanup(@() rng(old_rng));
core = iclrexp.make_core('mixed', plan.channel_dimensions, plan.gamma);
initialization = struct('type', 'mismatched', 'mix', plan.mix, 'noise_scale', 0.5);
log_status(work, 'started', sprintf('Requested stage: %s', stage));
cases = cell(numel(plan.noises), 1);
exports = repmat({'frozen_map_deployment_surrogate_ranking.json'}, 1, numel(plan.noises));

for noise_index = 1:numel(plan.noises)
    folder = fullfile(work, sprintf('noise_%03d', round(100 * plan.noises(noise_index))));
    if ~isfolder(folder)
        mkdir(folder);
    end
    payload = jsondecode(fileread(fullfile(root, 'python', 'exports', exports{noise_index})));
    index = find([payload.maps.map_index] == plan.base_map_ids(noise_index));
    assert(isscalar(index), 'The specified base-map index is missing or ambiguous.');
    denoiser = payload.maps(index).denoiser;
    configuration = struct('nu', plan.noises(noise_index), ...
        'base_map_id', plan.base_map_ids(noise_index), 'denoiser', denoiser, 'plan', plan);
    freeze_json(fullfile(folder, 'configuration.json'), configuration);
    fit_file = fullfile(folder, 'fitted.mat');
    if isfile(fit_file)
        loaded = load(fit_file, 'model');
        model = loaded.model;
    else
        log_status(work, 'fitting', sprintf('nu=%.3g, base map %d.', configuration.nu, configuration.base_map_id));
        se = iclrexp.run_se(plan.dimensions(1, :), core, configuration.nu, initialization, ...
            denoiser, plan.horizon, plan.fit_rows, plan.fit_seeds(noise_index), false);
        [methods, checks, analytic] = fit_methods(se, core, configuration, plan);
        model = struct('configuration', configuration, 'methods', {methods}, ...
            'fit_checks', checks, 'analytic_reference', analytic);
        save(fit_file, 'model');
        freeze_json(fullfile(folder, 'frozen_readouts.json'), methods);
        freeze_json(fullfile(folder, 'fit_checks.json'), checks);
        clear se
    end
    score_file = fullfile(folder, 'selection.mat');
    if isfile(score_file)
        loaded = load(score_file, 'selection');
        selection = loaded.selection;
    else
        score_stats = cell(2, 1);
        for repeat = 1:2
            log_status(work, 'scoring', sprintf('nu=%.3g, score seed %d.', ...
                configuration.nu, plan.score_seeds(noise_index, repeat)));
            se = iclrexp.run_se(plan.dimensions(1, :), core, configuration.nu, initialization, ...
                denoiser, plan.horizon, plan.score_rows, plan.score_seeds(noise_index, repeat), false);
            score_stats{repeat} = evaluate_methods(se, se.A, model.methods, core);
            clear se
        end
        scores = mean(cell2mat(cellfun(@(x) x.factor_mse, score_stats, 'UniformOutput', false)), 1);
        fitted_indices = find(cellfun(@(x) x.fitted, model.methods));
        [~, best] = min(scores(fitted_indices));
        selection = struct('overall_index', fitted_indices(best), 'mean_scores', scores, ...
            'feature_indices', zeros(1, 3));
        features = {'initial', 'first_field', 'full_history'};
        for feature_index = 1:3
            eligible = find(cellfun(@(x) x.fitted && strcmp(x.feature, features{feature_index}), model.methods));
            [~, best] = min(scores(eligible));
            selection.feature_indices(feature_index) = eligible(best);
        end
        save(score_file, 'selection', 'score_stats');
        freeze_json(fullfile(folder, 'selection.json'), selection);
    end
    reference_file = fullfile(folder, 'references.mat');
    if isfile(reference_file)
        loaded = load(reference_file, 'reference');
        reference = loaded.reference;
    else
        reference_stats = cell(2, 1);
        for repeat = 1:2
            log_status(work, 'references', sprintf('nu=%.3g, held-out SE seed %d.', ...
                configuration.nu, plan.reference_seeds(noise_index, repeat)));
            se = iclrexp.run_se(plan.dimensions(1, :), core, configuration.nu, initialization, ...
                denoiser, plan.horizon, plan.reference_rows, plan.reference_seeds(noise_index, repeat), false);
            reference_stats{repeat} = evaluate_methods(se, se.A, model.methods, core);
            clear se
        end
        factor = cell2mat(cellfun(@(x) x.factor_mse, reference_stats, 'UniformOutput', false));
        tensor = cell2mat(cellfun(@(x) x.tensor_nmse, reference_stats, 'UniformOutput', false));
        reference = struct('factor_mse', mean(factor, 1), 'tensor_nmse', mean(tensor, 1), ...
            'between_reference_gap', max(abs(factor(1, :) - factor(2, :))), ...
            'analytic_first_gap', max(abs(factor(:, 4) - model.analytic_reference.first_field_mse)), ...
            'passed', false);
        reference.passed = reference.between_reference_gap <= plan.maximum_reference_gap ...
            && reference.analytic_first_gap <= plan.maximum_reference_gap;
        save(reference_file, 'reference_stats', 'reference');
        freeze_json(fullfile(folder, 'reference_checks.json'), reference);
    end
    cases{noise_index} = struct('model', model, 'selection', selection, 'reference', reference);
    fprintf('nu=%.3g: selected %s, held-out MSE %.6f, first-field %.6f, references passed=%d\n', ...
        configuration.nu, model.methods{selection.overall_index}.name, ...
        reference.factor_mse(selection.overall_index), ...
        reference.factor_mse(selection.feature_indices(2)), reference.passed);
end
result = struct('stage', stage, 'plan', plan, 'cases', {cases});
if ~all(cellfun(@(x) x.reference.passed, cases))
    save(fullfile(work, 'completed.mat'), 'result');
    log_status(work, 'reference_check_failed', 'No finite-system evaluation started.');
    return
end
if strcmp(stage, 'fit')
    save(fullfile(work, 'fit_completed.mat'), 'result');
    log_status(work, 'fit_complete', 'Readouts and selections frozen; held-out SE checks passed.');
    return
end

summaries = cell(numel(plan.noises), size(plan.dimensions, 1));
for noise_index = 1:numel(plan.noises)
    current = cases{noise_index};
    folder = fullfile(work, sprintf('noise_%03d', round(100 * plan.noises(noise_index))), 'finite');
    if ~isfolder(folder)
        mkdir(folder);
    end
    for size_index = 1:size(plan.dimensions, 1)
        records = cell(numel(plan.finite_seeds), 1);
        for k = 1:numel(plan.finite_seeds)
            seed = plan.finite_seeds(k);
            filename = fullfile(folder, sprintf('size_%d_seed_%d.mat', size_index, seed));
            if isfile(filename)
                loaded = load(filename, 'record');
                record = loaded.record;
            else
                log_status(work, 'evaluating', sprintf('nu=%.3g, size %d/3, seed %d (%d/30).', ...
                    plan.noises(noise_index), size_index, seed, k));
                clock = tic;
                record = struct('seed', seed, 'dimensions', plan.dimensions(size_index, :), ...
                    'nu', plan.noises(noise_index), 'complete', false, 'error', '');
                try
                    instance = iclrexp.make_instance(record.dimensions, core, record.nu, initialization, seed);
                    amp = iclrexp.run_amp(instance, current.model.configuration.denoiser, plan.horizon, 'mixed');
                    stats = evaluate_methods(amp, instance.planted, current.model.methods, core);
                    record.factor_mse = stats.factor_mse;
                    record.tensor_nmse = stats.tensor_nmse;
                    record.raw_factor_path = raw_factor_path(amp, instance.planted);
                    record.realized_snr_db = 10 * log10(sum(instance.signal.^2, 'all') ...
                        / (instance.noise_variance * sum(instance.noise.^2, 'all')));
                    record.complete = all(isfinite(stats.factor_mse)) && all(isfinite(stats.tensor_nmse));
                    assert(record.complete, 'Nonfinite terminal readout result.');
                    record.seconds = toc(clock);
                    row_history = struct('planted', {instance.planted}, ...
                        'initial', {amp.X(:, 1)}, 'fields', {amp.B}, 'factor_iterates', {amp.X});
                    save(filename, 'record', 'row_history');
                    clear instance amp row_history
                catch problem
                    record.complete = false;
                    record.error = getReport(problem, 'extended', 'hyperlinks', 'off');
                    record.seconds = toc(clock);
                    save(filename, 'record');
                    clear instance amp row_history
                    fprintf('Failure retained: %s\n', record.error);
                end
            end
            records{k} = record;
        end
        summary = summarize_records(records, current, plan, size_index);
        summaries{noise_index, size_index} = summary;
        freeze_json(fullfile(folder, sprintf('size_%d_summary.json', size_index)), summary);
        fprintf('Completed readout losses: noise %g, size %d\n', plan.noises(noise_index), size_index);
    end
end
result.summaries = summaries;
freeze_json(fullfile(work, 'evaluation_summary.json'), summaries);
save(fullfile(work, 'completed.mat'), 'result');
log_status(work, 'complete', 'All required finite-system outcomes saved.');
end

function [methods, checks, analytic] = fit_methods(se, core, configuration, plan)
P = plan.mix;
Q0 = P.' * P + 0.25 * eye(2);
W0 = Q0 \ P.';
V0 = (eye(2) + 4 * (P * P.')) \ eye(2);
alpha = prod(plan.dimensions(1, :))^(1 / 3) ./ (configuration.nu * plan.dimensions(1, :));
first_weights = cell(3, 1);
risks = zeros(1, 3);
formula_error = 0;
for n = 1:3
    theta = iclrexp.core_map(core, {P, P, P}, n, alpha(n));
    K = iclrexp.core_map(core, {Q0, Q0, Q0}, n, alpha(n));
    gram = [Q0, P.' * theta; theta.' * P, theta.' * theta + K];
    cross = [P.'; theta.'];
    first_weights{n} = gram \ cross;
    covariance = (eye(2) + 4 * (P * P.') + theta * (K \ theta.')) \ eye(2);
    other = eye(2) - cross.' * first_weights{n};
    formula_error = max(formula_error, norm(covariance - other, 'fro'));
    risks(n) = trace(covariance) / 2;
end
analytic = struct('initial_mse', norm(P - eye(2), 'fro')^2 / 2 + 0.25, ...
    'calibrated_initial_mse', trace(V0) / 2, 'first_field_mse', mean(risks));
assert(formula_error <= 1e-10, 'Analytic Gaussian readout formulas disagree.');
assert(abs(analytic.initial_mse - 0.54125) < 1e-12, 'Initialization changed.');
methods = cell(16, 1);
methods{1} = method('raw_initial', 'initial', 0, false, repmat({eye(2)}, 3, 1));
methods{2} = method('calibrated_initial', 'initial', 0, false, repmat({W0}, 3, 1));
methods{3} = method('raw_final_iterate', 'final', 0, false, repmat({eye(2)}, 3, 1));
methods{4} = method('analytic_first_field', 'first_field', 0, false, first_weights);
normal_error = 0;
features = {'initial', 'first_field', 'full_history'};
gram_minima = zeros(3, 3);
index = 4;
for feature_index = 1:3
    grams = cell(3, 1);
    crosses = cell(3, 1);
    for n = 1:3
        H = feature_rows(se, n, features{feature_index});
        grams{n} = H.' * H / size(H, 1);
        crosses{n} = H.' * se.A{n} / size(H, 1);
        gram_minima(feature_index, n) = min(eig((grams{n} + grams{n}.') / 2));
    end
    for ridge = plan.ridges
        weights = cell(3, 1);
        for n = 1:3
            system = grams{n} + ridge * eye(size(grams{n}, 1));
            weights{n} = system \ crosses{n};
            normal_error = max(normal_error, norm(system * weights{n} - crosses{n}, 'fro') ...
                / max(1, norm(crosses{n}, 'fro')));
        end
        index = index + 1;
        methods{index} = method(sprintf('%s_ridge_%g', features{feature_index}, ridge), ...
            features{feature_index}, ridge, true, weights);
    end
end
stats = evaluate_methods(se, se.A, methods, core);
assert(normal_error < 1e-10, 'Readout normal equations failed.');
checks = struct('analytic_formula_error', formula_error, 'normal_equation_error', normal_error, ...
    'gram_minimum_eigenvalues', gram_minima, 'training_losses', stats.factor_mse);
end

function output = method(name, feature, ridge, fitted, weights)
output = struct('name', name, 'feature', feature, 'ridge', ridge, ...
    'fitted', fitted, 'weights', {weights});
end

function H = feature_rows(run, n, kind)
switch kind
    case 'initial'
        H = run.X{n, 1};
    case 'final'
        H = run.X{n, end};
    case 'first_field'
        H = [run.X{n, 1}, run.B{n, 1}];
    case 'full_history'
        H = [run.X{n, 1}, run.B{n, :}];
    otherwise
        error('Unknown terminal feature set.');
end
end

function stats = evaluate_methods(run, truth, methods, core)
% Prediction uses only the stored histories and frozen weights. Ground truth
% below is used solely for evaluation and moment-identity checks.
N = numel(truth);
Saa = cell(N, 1);
for n = 1:N
    Saa{n} = truth{n}.' * truth{n} / size(truth{n}, 1);
end
signal_energy = tensor_inner(core, Saa);
channel_count = sum(cellfun(@(x) size(x, 2), truth));
stats.factor_mse = zeros(1, numel(methods));
stats.tensor_nmse = zeros(1, numel(methods));
for k = 1:numel(methods)
    M = cell(N, 1);
    Q = cell(N, 1);
    moment_loss = 0;
    for n = 1:N
        H = feature_rows(run, n, methods{k}.feature);
        prediction = H * methods{k}.weights{n};
        count = size(H, 1);
        stats.factor_mse(k) = stats.factor_mse(k) + sum((prediction - truth{n}).^2, 'all') / count;
        M{n} = truth{n}.' * prediction / count;
        Q{n} = prediction.' * prediction / count;
        moment_loss = moment_loss + trace(Saa{n} + Q{n} - 2 * M{n});
    end
    stats.factor_mse(k) = stats.factor_mse(k) / channel_count;
    moment_loss = moment_loss / channel_count;
    assert(abs(moment_loss - stats.factor_mse(k)) < 1e-10 * max(1, abs(moment_loss)), ...
        'Direct and moment-based terminal MSE disagree.');
    stats.tensor_nmse(k) = (signal_energy + tensor_inner(core, Q) ...
        - 2 * tensor_inner(core, M)) / signal_energy;
end
end

function values = raw_factor_path(run, truth)
values = zeros(1, size(run.X, 2));
channel_count = sum(cellfun(@(x) size(x, 2), truth));
for t = 1:size(run.X, 2)
    for n = 1:numel(truth)
        values(t) = values(t) + sum((run.X{n, t} - truth{n}).^2, 'all') / size(truth{n}, 1);
    end
end
values = values / channel_count;
end

function value = tensor_inner(core, grams)
value = sum(iclrexp.core_map(core, grams, 1, 1) .* grams{1}, 'all');
end

function summary = summarize_records(records, current, plan, size_index)
complete = cellfun(@(x) x.complete, records);
summary = struct('nu', current.model.configuration.nu, 'dimensions', plan.dimensions(size_index, :), ...
    'required_seeds', numel(records), 'completed_seeds', sum(complete));
if ~all(complete)
    summary.failure = 'At least one required seed failed; no successful-subset decision.';
    return
end
loss = cell2mat(cellfun(@(x) x.factor_mse, records, 'UniformOutput', false));
tensor = cell2mat(cellfun(@(x) x.tensor_nmse, records, 'UniformOutput', false));
count = size(loss, 1);
mean_loss = mean(loss, 1);
summary.method_names = cellfun(@(x) x.name, current.model.methods, 'UniformOutput', false);
summary.mean_mse = mean_loss;
summary.realized_snr_db_mean = mean(cellfun(@(x) x.realized_snr_db, records));
summary.expected_energy_snr_db = 10 * log10(3.47 / ...
    (current.model.configuration.nu * prod(plan.dimensions(size_index, :))^(2 / 3)));
summary.mse_standard_error = std(loss, 0, 1) / sqrt(count);
summary.mean_tensor_nmse = mean(tensor, 1);
summary.tensor_standard_error = std(tensor, 0, 1) / sqrt(count);
summary.raw_factor_path = mean(cell2mat(cellfun(@(x) x.raw_factor_path, records, 'UniformOutput', false)), 1);
summary.se_prediction = current.reference.factor_mse;
summary.prediction_error = abs(mean_loss - current.reference.factor_mse);
quantile_arg = betaincinv(0.1, (count - 1) / 2, 0.5);
t95 = sqrt((count - 1) * (1 - quantile_arg) / quantile_arg);
first = current.selection.feature_indices(2);
full = current.selection.feature_indices(3);
selected = current.selection.overall_index;
primary = [first, selected];
assessments = cell(2, 1);
for k = 1:2
    index = primary(k);
    delta = loss(:, index) - loss(:, 2);
    row = struct('method_index', index, 'method_name', current.model.methods{index}.name, ...
        'gain_over_calibrated_initial', 1 - mean_loss(index) / mean_loss(2), ...
        'paired_difference_mean', mean(delta), 'paired_difference_se', std(delta) / sqrt(count), ...
        'paired_upper95', mean(delta) + t95 * std(delta) / sqrt(count), ...
        'improved_seed_count', sum(delta < 0), 'prediction_error', summary.prediction_error(index));
    assessments{k} = row;
end
summary.primary = vertcat(assessments{:});
delta = loss(:, full) - loss(:, first);
summary.full_minus_first = struct('mean', mean(delta), 'standard_error', std(delta) / sqrt(count), ...
    'upper95', mean(delta) + t95 * std(delta) / sqrt(count), 'improved_seed_count', sum(delta < 0));
fitted_indices = find(cellfun(@(x) x.fitted, current.model.methods));
[minimum, position] = min(mean_loss(fitted_indices));
summary.selected_index = selected;
summary.first_field_index = first;
summary.full_history_index = full;
summary.best_fitted_mean_index = fitted_indices(position);
summary.selected_empirical_rank = 1 + sum(mean_loss(fitted_indices) < mean_loss(selected));
summary.observed_relative_regret = (mean_loss(selected) - minimum) / minimum;
end

function freeze_json(filename, value)
encoded = jsonencode(value, 'PrettyPrint', true);
if isfile(filename)
    assert(isequaln(jsondecode(fileread(filename)), jsondecode(encoded)), 'Frozen output differs.');
else
    file = fopen(filename, 'w');
    assert(file >= 0, 'Cannot create output file.');
    closer = onCleanup(@() fclose(file));
    fprintf(file, '%s\n', encoded);
end
end

function log_status(work, phase, message)
timestamp = char(datetime('now', 'Format', 'yyyy-MM-dd HH:mm:ss'));
file = fopen(fullfile(work, 'status.json'), 'w');
assert(file >= 0);
fprintf(file, '%s\n', jsonencode(struct('timestamp', timestamp, 'phase', phase, 'message', message), ...
    'PrettyPrint', true));
fclose(file);
file = fopen(fullfile(work, 'progress.log'), 'a');
assert(file >= 0);
fprintf(file, '%s %s: %s\n', timestamp, phase, message);
fclose(file);
fprintf('%s %s: %s\n', timestamp, phase, message);
end
