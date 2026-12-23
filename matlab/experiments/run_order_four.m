function outputs = run_order_four(config_path)
%RUN_ORDER_FOUR Run the minimal fourth-order general-core experiment.
%
% The finite-size run reports the mode-one off-diagonal K/Omega trajectory
% and pooled full-history errors. A separate deterministic population map
% checks the order-N local-stability exponent N-1=3.

if nargin < 1
    config_path = fullfile('configs', 'order_four.json');
end
[config, source_config_path] = iclrexp.load_config(config_path);
validate_order_four_config(config);
config_path = iclrexp.portable_config_path(source_config_path);

root_dir = iclrexp.repository_root();
raw_dir = fullfile(root_dir, 'results', 'raw');
table_dir = fullfile(root_dir, 'results', 'tables');
figure_dir = fullfile(root_dir, 'results', 'figures');
log_dir = fullfile(root_dir, 'results', 'logs');
if ~isfolder(raw_dir), mkdir(raw_dir); end
if ~isfolder(table_dir), mkdir(table_dir); end
if ~isfolder(figure_dir), mkdir(figure_dir); end
if ~isfolder(log_dir), mkdir(log_dir); end

tag = char(config.name);
log_file = fullfile(log_dir, ['order_four_', tag, '.log']);
diary(log_file);
diary_cleanup = onCleanup(@() diary('off'));

checks = verify_order_four_operators();
writetable(checks, fullfile(table_dir, ...
    ['order_four_checks_', tag, '.csv']));
if ~all(checks.passed)
    error('Fourth-order operator checks failed.');
end

[trajectory, summary, trajectory_raw] = ...
    evaluate_order_four_trajectory(config.trajectory);
writetable(trajectory, fullfile(table_dir, ...
    ['order_four_trajectory_', tag, '.csv']));
writetable(summary, fullfile(table_dir, ...
    ['order_four_summary_', tag, '.csv']));

[local_points, local_summary, local_raw] = ...
    evaluate_order_four_local_stability(config.local_stability);
writetable(local_points, fullfile(table_dir, ...
    ['order_four_local_stability_', tag, '.csv']));
writetable(local_summary, fullfile(table_dir, ...
    ['order_four_local_stability_summary_', tag, '.csv']));

copyfile(source_config_path, fullfile(raw_dir, ...
    ['config_order_four_', tag, '.json']));
save(fullfile(raw_dir, ['order_four_', tag, '.mat']), ...
    'config', 'config_path', 'checks', 'trajectory', 'summary', ...
    'trajectory_raw', 'local_points', 'local_summary', 'local_raw', ...
    '-v7.3');
plot_order_four(trajectory, summary, local_points, local_summary, ...
    figure_dir, tag);

outputs.config = config;
outputs.checks = checks;
outputs.trajectory = trajectory;
outputs.summary = summary;
outputs.local_points = local_points;
outputs.local_summary = local_summary;

fprintf('\nFourth-order experiment complete: %s\n', tag);
disp(local_summary);
end

function [trajectory_table, summary_table, raw] = ...
        evaluate_order_four_trajectory(experiment)
dimension_sets = double(experiment.dimension_sets);
T = double(experiment.horizon);
seeds = double(experiment.seeds(:));
core = iclrexp.make_core('mixed', [2, 2, 2, 2], ...
    double(experiment.gamma));
size_count = size(dimension_sets, 1);
trajectory_rows = repmat(trajectory_row_template(), ...
    size_count * numel(seeds) * (T + 1), 1);
summary_rows = repmat(summary_row_template(), ...
    size_count * numel(seeds), 1);
trajectory_cursor = 0;
summary_cursor = 0;
raw.by_size = cell(size_count, 1);

for size_index = 1:size_count
    dimensions = dimension_sets(size_index, :);
    se = iclrexp.run_se(dimensions, core, experiment.nu, ...
        experiment.initialization, experiment.denoiser, T, ...
        experiment.se_samples, experiment.se_seed + size_index - 1, false);
    raw.by_size{size_index}.se = compact_se(se);
    raw.by_size{size_index}.empirical = cell(numel(seeds), 1);
    for seed_index = 1:numel(seeds)
        seed = seeds(seed_index);
        instance = iclrexp.make_instance(dimensions, core, ...
            experiment.nu, experiment.initialization, seed);
        amp = iclrexp.run_amp(instance, experiment.denoiser, T, 'mixed');
        [seed_trajectory, seed_summary, empirical] = ...
            summarize_seed(amp, se, instance, T, size_index);
        row_count = height(seed_trajectory);
        trajectory_rows((trajectory_cursor + 1):(trajectory_cursor + row_count)) ...
            = table2struct(seed_trajectory);
        trajectory_cursor = trajectory_cursor + row_count;
        summary_cursor = summary_cursor + 1;
        summary_rows(summary_cursor) = table2struct(seed_summary);
        raw.by_size{size_index}.empirical{seed_index} = empirical;
        fprintf('  N=4 size=[%d %d %d %d], seed=%d complete\n', ...
            dimensions, seed);
    end
end

raw.dimension_sets = dimension_sets;
raw.seeds = seeds;
raw.core = core;
raw.horizon = T;
trajectory_table = struct2table(trajectory_rows(1:trajectory_cursor));
summary_table = struct2table(summary_rows(1:summary_cursor));
end

function [trajectory, summary, empirical] = ...
        summarize_seed(amp, se, instance, T, size_index)
N = numel(instance.dimensions);
dimensions = instance.dimensions;
geometric_size = prod(dimensions)^(1 / N);
trajectory_rows = repmat(trajectory_row_template(), T + 1, 1);

m_metric = pooled_metric();
q_metric = pooled_metric();
k_metric = pooled_metric();
omega_metric = pooled_metric();
residual_covariance = cell(N, T + 1, T + 1);

for mode = 1:N
    for t = 0:T
        m_metric = add_pooled(m_metric, ...
            amp.M{mode, t + 1}, se.M{mode, t + 1});
        for s = 0:t
            q_metric = add_pooled(q_metric, ...
                amp.Q{mode, s + 1, t + 1}, ...
                se.Q{mode, s + 1, t + 1});
            empirical_k = amp.residual{mode, s + 1}.' ...
                * amp.residual{mode, t + 1} / dimensions(mode);
            residual_covariance{mode, s + 1, t + 1} = empirical_k;
            residual_covariance{mode, t + 1, s + 1} = empirical_k.';
            k_metric = add_pooled(k_metric, empirical_k, ...
                se.K{mode, s + 1, t + 1});
        end
        if t > 0
            omega_metric = add_pooled(omega_metric, ...
                amp.Omega{mode, t + 1}, se.Omega{mode, t + 1});
        end
    end
end

for t = 0:T
    empirical_k = residual_covariance{1, t + 1, t + 1};
    expected_k = se.K{1, t + 1, t + 1};
    empirical_omega = amp.Omega{1, t + 1};
    expected_omega = se.Omega{1, t + 1};
    row = trajectory_row_template();
    row.size_index = size_index;
    row.i1 = dimensions(1);
    row.i2 = dimensions(2);
    row.i3 = dimensions(3);
    row.i4 = dimensions(4);
    row.tensor_elements = prod(dimensions);
    row.geometric_size = geometric_size;
    row.seed = instance.seed;
    row.time = t;
    row.empirical_k12 = empirical_k(1, 2);
    row.se_k12 = expected_k(1, 2);
    row.k12_absolute_error = abs(empirical_k(1, 2) - expected_k(1, 2));
    row.empirical_omega12 = empirical_omega(1, 2);
    row.se_omega12 = expected_omega(1, 2);
    row.omega12_absolute_error = ...
        abs(empirical_omega(1, 2) - expected_omega(1, 2));
    trajectory_rows(t + 1) = row;
end

summary_row = summary_row_template();
summary_row.size_index = size_index;
summary_row.i1 = dimensions(1);
summary_row.i2 = dimensions(2);
summary_row.i3 = dimensions(3);
summary_row.i4 = dimensions(4);
summary_row.tensor_elements = prod(dimensions);
summary_row.geometric_size = geometric_size;
summary_row.seed = instance.seed;
summary_row.m_history_pooled_relative_error = pooled_relative(m_metric);
summary_row.q_history_pooled_relative_error = pooled_relative(q_metric);
summary_row.k_history_pooled_relative_error = pooled_relative(k_metric);
summary_row.omega_history_pooled_relative_error = ...
    pooled_relative(omega_metric);
summary_row.maximum_m_block_error = m_metric.maximum_error;
summary_row.maximum_q_block_error = q_metric.maximum_error;
summary_row.maximum_k_block_error = k_metric.maximum_error;
summary_row.maximum_omega_block_error = omega_metric.maximum_error;
summary_row.k_block_absolute_rms = sqrt(k_metric.error_squared ...
    / max(k_metric.count, 1));

trajectory = struct2table(trajectory_rows);
summary = struct2table(summary_row);
empirical.M = amp.M;
empirical.Q = amp.Q;
empirical.Theta = amp.Theta;
empirical.Omega = amp.Omega;
empirical.residual_covariance = residual_covariance;
empirical.seed = instance.seed;
empirical.dimensions = dimensions;
end

function [points, summary, raw] = ...
        evaluate_order_four_local_stability(experiment)
mode_ratios = double(experiment.mode_ratios(:).');
N = numel(mode_ratios);
d = double(experiment.channel_dimension);
target_exponent = N - 1;
geometric_ratio = prod(mode_ratios)^(1 / N);
beta = geometric_ratio ./ (double(experiment.nu) * mode_ratios(:));
core = iclrexp.make_core('mixed', repmat(2, 1, N), ...
    double(experiment.gamma));
H = eye(d) / sqrt(d);
overlaps = repmat({H}, N, 1);
covariances = repmat({eye(d)}, N, 1);
K = cell(N, 1);
theta_unit = cell(N, 1);
limit_next = zeros(N, 1);
min_k_eigenvalue = inf;

for mode = 1:N
    K{mode} = iclrexp.core_map( ...
        core, covariances, mode, beta(mode));
    K{mode} = (K{mode} + K{mode}.') / 2;
    theta_unit{mode} = iclrexp.core_map( ...
        core, overlaps, mode, beta(mode));
    zero_jacobian = population_tanh_jacobian(K{mode}, ...
        experiment.denoiser, ...
        experiment.integration_absolute_tolerance, ...
        experiment.integration_relative_tolerance);
    limit_next(mode) = norm(theta_unit{mode} * zero_jacobian, 'fro');
    min_k_eigenvalue = min(min_k_eigenvalue, min(eig(K{mode})));
end
[ratio_limit, dominant_mode_at_limit] = max(limit_next);

epsilons = double(experiment.epsilons(:));
next_by_mode = zeros(numel(epsilons), N);
homogeneity_error = zeros(numel(epsilons), N);
theta = cell(N, numel(epsilons));
for epsilon_index = 1:numel(epsilons)
    scaled_overlaps = repmat({epsilons(epsilon_index) * H}, N, 1);
    for mode = 1:N
        theta{mode, epsilon_index} = iclrexp.core_map( ...
            core, scaled_overlaps, mode, beta(mode));
        theta_reference = epsilons(epsilon_index)^target_exponent ...
            * theta_unit{mode};
        homogeneity_error(epsilon_index, mode) = norm( ...
            theta{mode, epsilon_index} - theta_reference, 'fro') ...
            / max(norm(theta_reference, 'fro'), realmin);
        field_covariance = K{mode} ...
            + theta{mode, epsilon_index}.' ...
            * theta{mode, epsilon_index};
        average_jacobian = population_tanh_jacobian( ...
            field_covariance, experiment.denoiser, ...
            experiment.integration_absolute_tolerance, ...
            experiment.integration_relative_tolerance);
        next_overlap = theta{mode, epsilon_index} * average_jacobian;
        next_by_mode(epsilon_index, mode) = norm(next_overlap, 'fro');
    end
end

[epsilon_next, dominant_mode] = max(next_by_mode, [], 2);
power_ratio = epsilon_next ./ epsilons.^target_exponent;
local_slope = diff(log(epsilon_next)) ./ diff(log(epsilons));
local_slope_to_next = [local_slope; NaN];
fit_mask = epsilons >= double(experiment.fit_min_epsilon) ...
    & epsilons <= double(experiment.fit_max_epsilon);
fit_coefficients = polyfit( ...
    log(epsilons(fit_mask)), log(epsilon_next(fit_mask)), 1);
fit_slope = fit_coefficients(1);
observed = log(epsilon_next(fit_mask));
fitted = polyval(fit_coefficients, log(epsilons(fit_mask)));
fit_r_squared = 1 - sum((observed - fitted).^2) ...
    / sum((observed - mean(observed)).^2);
max_homogeneity_error = max(homogeneity_error, [], 'all');
passed = abs(fit_slope - target_exponent) ...
    <= double(experiment.slope_tolerance) ...
    && min_k_eigenvalue > double(experiment.positivity_tolerance) ...
    && max_homogeneity_error < 1e-12;

points = table(epsilons, epsilon_next, power_ratio, ...
    local_slope_to_next, dominant_mode, next_by_mode(:, 1), ...
    next_by_mode(:, 2), next_by_mode(:, 3), next_by_mode(:, 4), ...
    'VariableNames', {'epsilon_0', 'epsilon_1', ...
    'epsilon_1_over_epsilon_0_cubed', ...
    'local_log_log_slope_to_next', 'dominant_mode', ...
    'mode_1_epsilon_1', 'mode_2_epsilon_1', ...
    'mode_3_epsilon_1', 'mode_4_epsilon_1'});
summary = table(N, d, target_exponent, fit_slope, fit_r_squared, ...
    ratio_limit, min(power_ratio(fit_mask)), ...
    max(power_ratio(fit_mask)), min_k_eigenvalue, ...
    dominant_mode_at_limit, max_homogeneity_error, ...
    double(experiment.fit_min_epsilon), ...
    double(experiment.fit_max_epsilon), ...
    double(experiment.slope_tolerance), passed, ...
    'VariableNames', {'mode_count', 'channel_dimension', ...
    'target_exponent', 'fit_slope', 'fit_r_squared', ...
    'population_ratio_limit', 'fit_ratio_min', 'fit_ratio_max', ...
    'min_k_eigenvalue', 'dominant_mode_at_limit', ...
    'max_core_homogeneity_error', 'fit_min_epsilon', ...
    'fit_max_epsilon', 'slope_tolerance', 'passed'});

raw.beta = beta;
raw.core = core;
raw.H = H;
raw.K = K;
raw.theta_unit = theta_unit;
raw.theta = theta;
raw.next_by_mode = next_by_mode;
raw.limit_next_by_mode = limit_next;
raw.homogeneity_error = homogeneity_error;
if ~passed
    error('Fourth-order local-stability checks failed.');
end
end

function checks = verify_order_four_operators()
rng(4001, 'twister');
names = strings(4, 1);
values = zeros(4, 1);
tolerances = [0; 1e-12; 1e-12; 2e-8];
core = iclrexp.make_core('mixed', [2, 2, 2, 2], 0.57);
expected_core = zeros(2, 2, 2, 2);
expected_core(1, 1, 1, 1) = 1;
expected_core(2, 2, 2, 2) = 1;
expected_core(1, 2, 2, 2) = 0.57;
expected_core(2, 1, 2, 2) = 0.57;
expected_core(2, 2, 1, 2) = 0.57;
expected_core(2, 2, 2, 1) = 0.57;
names(1) = "four_order_mixed_core";
values(1) = norm(core(:) - expected_core(:));

dimensions = [2, 3, 2, 2];
factors = cell(4, 1);
for mode = 1:4
    factors{mode} = randn(dimensions(mode), 2);
end
generated = iclrexp.tensor_from_factors(factors, core);
explicit = explicit_tensor_four(factors, core);
names(2) = "four_order_tensor_generator";
values(2) = relative_error(generated, explicit);

gaussian_tensor = randn(dimensions);
scale = 2.3;
serialized = iclrexp.mode_field( ...
    gaussian_tensor, factors, core, 2, scale);
direct = explicit_mode_two_field_four( ...
    gaussian_tensor, factors, core, scale);
names(3) = "four_order_tuple_serialization";
values(3) = relative_error(serialized, direct);

matrices = {randn(2), randn(2), randn(2), randn(2)};
direction = randn(2);
epsilon = 1e-6;
plus_arguments = matrices;
minus_arguments = matrices;
plus_arguments{4} = plus_arguments{4} + epsilon * direction;
minus_arguments{4} = minus_arguments{4} - epsilon * direction;
finite_difference = (iclrexp.core_map( ...
    core, plus_arguments, 1, 1.4) - iclrexp.core_map( ...
    core, minus_arguments, 1, 1.4)) / (2 * epsilon);
analytic = iclrexp.core_derivative( ...
    core, matrices, 1, 4, direction, 1.4);
names(4) = "four_order_core_derivative";
values(4) = relative_error(finite_difference, analytic);

passed = values <= tolerances;
checks = table(names, values, tolerances, passed);
disp(checks);
end

function tensor = explicit_tensor_four(factors, core)
dimensions = cellfun(@(x) size(x, 1), factors);
dimensions = dimensions(:).';
tensor = zeros(dimensions);
for i1 = 1:dimensions(1)
    for i2 = 1:dimensions(2)
        for i3 = 1:dimensions(3)
            for i4 = 1:dimensions(4)
                for a = 1:2
                    for b = 1:2
                        for c = 1:2
                            for d = 1:2
                                tensor(i1, i2, i3, i4) = ...
                                    tensor(i1, i2, i3, i4) ...
                                    + core(a, b, c, d) ...
                                    * factors{1}(i1, a) ...
                                    * factors{2}(i2, b) ...
                                    * factors{3}(i3, c) ...
                                    * factors{4}(i4, d);
                            end
                        end
                    end
                end
            end
        end
    end
end
end

function field = explicit_mode_two_field_four(tensor, factors, core, scale)
dimensions = size(tensor);
field = zeros(dimensions(2), 2);
for i2 = 1:dimensions(2)
    for b = 1:2
        for i1 = 1:dimensions(1)
            for i3 = 1:dimensions(3)
                for i4 = 1:dimensions(4)
                    for a = 1:2
                        for c = 1:2
                            for d = 1:2
                                field(i2, b) = field(i2, b) ...
                                    + tensor(i1, i2, i3, i4) ...
                                    * core(a, b, c, d) ...
                                    * factors{1}(i1, a) ...
                                    * factors{3}(i3, c) ...
                                    * factors{4}(i4, d) / scale;
                            end
                        end
                    end
                end
            end
        end
    end
end
end

function average_jacobian = population_tanh_jacobian( ...
        covariance, denoiser, absolute_tolerance, relative_tolerance)
covariance = (covariance + covariance.') / 2;
weight = double(denoiser.weight);
amplitude = double(denoiser.amplitude);
d = size(weight, 2);
mean_slopes = zeros(d, 1);
normalizer = 1 / sqrt(2 * pi);
for output = 1:d
    variance = weight(:, output).' * covariance * weight(:, output);
    if variance < -1e-12
        error('The transformed-field variance is negative.');
    end
    standard_deviation = sqrt(max(variance, 0));
    integrand = @(z) sech(standard_deviation * z).^2 ...
        .* exp(-z.^2 / 2) * normalizer;
    mean_slopes(output) = amplitude * integral( ...
        integrand, -Inf, Inf, 'AbsTol', absolute_tolerance, ...
        'RelTol', relative_tolerance);
end
average_jacobian = weight * diag(mean_slopes);
end

function plot_order_four(trajectory, summary, local_points, ...
        local_summary, figure_dir, tag)
color_empirical = [0.00, 0.45, 0.70];
color_se = [0.85, 0.33, 0.10];
color_secondary = [0.47, 0.67, 0.19];
largest_size = max(trajectory.size_index);
largest = trajectory(trajectory.size_index == largest_size, :);
times = unique(largest.time);
[k_mean, k_sem, k_se] = grouped_trajectory( ...
    largest, times, 'empirical_k12', 'se_k12');
[omega_mean, omega_sem, omega_se] = grouped_trajectory( ...
    largest, times, 'empirical_omega12', 'se_omega12');
size_indices = unique(summary.size_index);
[geometric_sizes, k_error_mean, k_error_sem] = grouped_summary( ...
    summary, size_indices, 'k_history_pooled_relative_error');
[~, omega_error_mean, omega_error_sem] = grouped_summary( ...
    summary, size_indices, 'omega_history_pooled_relative_error');

figure_handle = figure('Visible', 'off', 'Color', 'w', ...
    'Position', [100, 100, 980, 720]);
layout = tiledlayout(2, 2, ...
    'TileSpacing', 'compact', 'Padding', 'compact');

nexttile;
errorbar(times, k_mean, k_sem, 'o-', 'Color', color_empirical, ...
    'MarkerFaceColor', color_empirical, 'LineWidth', 1.3);
hold on;
plot(times, k_se, 's--', 'Color', color_se, ...
    'MarkerFaceColor', color_se, 'LineWidth', 1.3);
hold off;
grid on;
xlabel('Iteration t');
ylabel('K_1^{t,t}(1,2)');
legend('Empirical mean \pm s.e.', 'Population SE', ...
    'Location', 'best');
title('(a) Fourth-order non-diagonal K');

nexttile;
omega_mask = times > 0;
errorbar(times(omega_mask), omega_mean(omega_mask), ...
    omega_sem(omega_mask), 'o-', 'Color', color_empirical, ...
    'MarkerFaceColor', color_empirical, 'LineWidth', 1.3);
hold on;
plot(times(omega_mask), omega_se(omega_mask), 's--', ...
    'Color', color_se, 'MarkerFaceColor', color_se, 'LineWidth', 1.3);
hold off;
grid on;
xlabel('Iteration t');
ylabel('\Omega_1^t(1,2)');
legend('Empirical mean \pm s.e.', 'Population SE', ...
    'Location', 'best');
title('(b) Fourth-order mixed-time reaction');

nexttile;
errorbar(geometric_sizes, k_error_mean, k_error_sem, 'o-', ...
    'Color', color_empirical, 'MarkerFaceColor', color_empirical, ...
    'LineWidth', 1.3);
hold on;
errorbar(geometric_sizes, omega_error_mean, omega_error_sem, 's-', ...
    'Color', color_secondary, 'MarkerFaceColor', color_secondary, ...
    'LineWidth', 1.3);
hold off;
grid on;
xlabel('Geometric mode size');
ylabel('Pooled relative error');
legend('K history', '\Omega history', 'Location', 'best');
title('(c) Fourth-order finite-size calibration');

nexttile;
loglog(local_points.epsilon_0, local_points.epsilon_1, 'o-', ...
    'Color', color_empirical, 'MarkerFaceColor', color_empirical, ...
    'LineWidth', 1.3);
hold on;
guide = local_summary.population_ratio_limit ...
    * local_points.epsilon_0.^local_summary.target_exponent;
loglog(local_points.epsilon_0, guide, '--', ...
    'Color', color_se, 'LineWidth', 1.3);
hold off;
grid on;
xlabel('\epsilon_0');
ylabel('\epsilon_1');
legend('Population SE map', 'C_0 \epsilon_0^3', ...
    'Location', 'northwest');
title(sprintf('(d) Local slope %.3f', local_summary.fit_slope));

set(findall(layout, '-property', 'FontName'), 'FontName', 'Helvetica');
set(findall(layout, '-property', 'FontSize'), 'FontSize', 9.5);
exportgraphics(figure_handle, fullfile(figure_dir, ...
    ['order_four_', tag, '.pdf']), 'ContentType', 'vector');
exportgraphics(figure_handle, fullfile(figure_dir, ...
    ['order_four_', tag, '.png']), 'Resolution', 220);
close(figure_handle);
end

function [empirical_mean, empirical_sem, se_value] = ...
        grouped_trajectory(table_value, groups, empirical_name, se_name)
empirical_mean = zeros(size(groups));
empirical_sem = zeros(size(groups));
se_value = zeros(size(groups));
for index = 1:numel(groups)
    mask = table_value.time == groups(index);
    values = table_value.(empirical_name)(mask);
    empirical_mean(index) = mean(values);
    empirical_sem(index) = std(values) / sqrt(numel(values));
    se_value(index) = mean(table_value.(se_name)(mask));
end
end

function [sizes, means, sems] = ...
        grouped_summary(table_value, groups, variable_name)
sizes = zeros(size(groups));
means = zeros(size(groups));
sems = zeros(size(groups));
for index = 1:numel(groups)
    mask = table_value.size_index == groups(index);
    values = table_value.(variable_name)(mask);
    sizes(index) = mean(table_value.geometric_size(mask));
    means(index) = mean(values);
    sems(index) = std(values) / sqrt(numel(values));
end
end

function metric = pooled_metric()
metric.error_squared = 0;
metric.reference_squared = 0;
metric.maximum_error = 0;
metric.count = 0;
end

function metric = add_pooled(metric, actual, expected)
error_value = norm(actual - expected, 'fro');
metric.error_squared = metric.error_squared + error_value^2;
metric.reference_squared = metric.reference_squared ...
    + norm(expected, 'fro')^2;
metric.maximum_error = max(metric.maximum_error, error_value);
metric.count = metric.count + 1;
end

function value = pooled_relative(metric)
value = sqrt(metric.error_squared / max(metric.reference_squared, eps));
end

function summary = compact_se(se)
summary = rmfield(se, {'A', 'X', 'U', 'B'});
end

function value = relative_error(actual, expected)
value = norm(actual(:) - expected(:)) / max(norm(expected(:)), eps);
end

function row = trajectory_row_template()
row = struct('size_index', 0, 'i1', 0, 'i2', 0, 'i3', 0, ...
    'i4', 0, 'tensor_elements', 0, 'geometric_size', 0, ...
    'seed', 0, 'time', 0, 'empirical_k12', 0, 'se_k12', 0, ...
    'k12_absolute_error', 0, 'empirical_omega12', 0, ...
    'se_omega12', 0, 'omega12_absolute_error', 0);
end

function row = summary_row_template()
row = struct('size_index', 0, 'i1', 0, 'i2', 0, 'i3', 0, ...
    'i4', 0, 'tensor_elements', 0, 'geometric_size', 0, 'seed', 0, ...
    'm_history_pooled_relative_error', 0, ...
    'q_history_pooled_relative_error', 0, ...
    'k_history_pooled_relative_error', 0, ...
    'omega_history_pooled_relative_error', 0, ...
    'maximum_m_block_error', 0, 'maximum_q_block_error', 0, ...
    'maximum_k_block_error', 0, 'maximum_omega_block_error', 0, ...
    'k_block_absolute_rms', 0);
end

function validate_order_four_config(config)
if ~isfield(config, 'name') || ~isfield(config, 'trajectory') ...
        || ~isfield(config, 'local_stability')
    error('The fourth-order configuration is incomplete.');
end
trajectory = config.trajectory;
required_trajectory = {'dimension_sets', 'nu', 'gamma', 'horizon', ...
    'se_samples', 'se_seed', 'seeds', 'initialization', 'denoiser'};
require_fields(trajectory, required_trajectory, 'trajectory');
dimension_sets = double(trajectory.dimension_sets);
if size(dimension_sets, 2) ~= 4 || any(dimension_sets <= 0, 'all') ...
        || any(dimension_sets ~= floor(dimension_sets), 'all')
    error('trajectory.dimension_sets must contain positive four-mode sizes.');
end
if trajectory.nu <= 0 || trajectory.horizon < 1 ...
        || trajectory.se_samples < 100
    error('The trajectory normalization or sampling configuration is invalid.');
end
if numel(trajectory.seeds) < 1
    error('At least one trajectory seed is required.');
end
local = config.local_stability;
required_local = {'mode_ratios', 'nu', 'channel_dimension', 'gamma', ...
    'denoiser', 'epsilons', 'fit_min_epsilon', 'fit_max_epsilon', ...
    'integration_absolute_tolerance', ...
    'integration_relative_tolerance', 'slope_tolerance', ...
    'positivity_tolerance'};
require_fields(local, required_local, 'local_stability');
if numel(local.mode_ratios) ~= 4 || any(local.mode_ratios <= 0) ...
        || local.channel_dimension ~= 2 || local.nu <= 0
    error('The local-stability block must specify four positive mode ratios.');
end
epsilons = double(local.epsilons(:));
if any(epsilons <= 0) || any(diff(epsilons) <= 0) ...
        || local.fit_min_epsilon < min(epsilons) ...
        || local.fit_max_epsilon > max(epsilons) ...
        || local.fit_min_epsilon >= local.fit_max_epsilon
    error('The fourth-order local-stability epsilon grid is invalid.');
end
if sum(epsilons >= local.fit_min_epsilon ...
        & epsilons <= local.fit_max_epsilon) < 3
    error('At least three epsilon values must lie in the fit window.');
end
end

function require_fields(block, fields, block_name)
for index = 1:numel(fields)
    if ~isfield(block, fields{index})
        error('Missing configuration field: %s.%s', ...
            block_name, fields{index});
    end
end
end
