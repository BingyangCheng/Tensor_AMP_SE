function outputs = run_local_stability(config_path)
%RUN_LOCAL_STABILITY Evaluate the population SE map near zero overlap.
%
% This is a deterministic population calculation. Stein's identity gives
% M_next = Theta * E[D f(B)] for B ~ N(0, K + Theta' * Theta).
% It tests the local exponent only and does not scan for a phase transition.

if nargin < 1
    config_path = fullfile('configs', 'local_stability.json');
end
[config, source_config_path] = iclrexp.load_config(config_path);
config_path = iclrexp.portable_config_path(source_config_path);
validate_local_config(config);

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
log_file = fullfile(log_dir, ['local_stability_', tag, '.log']);
log_handle = fopen(log_file, 'w');
if log_handle < 0
    error('Could not create local-stability log: %s', log_file);
end
fclose(log_handle);
diary(log_file);
diary_cleanup = onCleanup(@() diary('off'));

mode_ratios = double(config.mode_ratios(:).');
N = numel(mode_ratios);
d = double(config.channel_dimension);
target_exponent = N - 1;
geometric_ratio = prod(mode_ratios)^(1 / N);
beta = geometric_ratio ./ (double(config.nu) * mode_ratios(:));
core = iclrexp.make_core(config.core.kind, ...
    config.core.dimensions, config.core.gamma);
core_dimensions = size(core);
core_dimensions(end + 1:N) = 1;
if any(core_dimensions ~= d)
    error('Every core channel dimension must equal channel_dimension.');
end

H = eye(d) / sqrt(d);
overlaps = repmat({H}, N, 1);
covariances = repmat({eye(d)}, N, 1);
K = cell(N, 1);
theta_unit = cell(N, 1);
limit_next = zeros(N, 1);
min_k_eigenvalue = inf;
absolute_tolerance = double(config.integration_absolute_tolerance);
relative_tolerance = double(config.integration_relative_tolerance);
for mode = 1:N
    K{mode} = iclrexp.core_map( ...
        core, covariances, mode, beta(mode));
    K{mode} = (K{mode} + K{mode}.') / 2;
    theta_unit{mode} = iclrexp.core_map( ...
        core, overlaps, mode, beta(mode));
    zero_jacobian = population_tanh_jacobian( ...
        K{mode}, config.denoiser, absolute_tolerance, relative_tolerance);
    limit_next(mode) = norm(theta_unit{mode} * zero_jacobian, 'fro');
    min_k_eigenvalue = min( ...
        min_k_eigenvalue, min(eig(K{mode})));
end
[ratio_limit, dominant_mode_at_limit] = max(limit_next);

epsilons = double(config.epsilons(:));
epsilon_count = numel(epsilons);
theta = cell(N, epsilon_count);
next_by_mode = zeros(epsilon_count, N);
homogeneity_error = zeros(epsilon_count, N);
for epsilon_index = 1:epsilon_count
    scaled_overlaps = repmat( ...
        {epsilons(epsilon_index) * H}, N, 1);
    for mode = 1:N
        theta{mode, epsilon_index} = iclrexp.core_map( ...
            core, scaled_overlaps, mode, beta(mode));
        theta_reference = epsilons(epsilon_index)^target_exponent ...
            * theta_unit{mode};
        homogeneity_error(epsilon_index, mode) = norm( ...
            theta{mode, epsilon_index} - theta_reference, 'fro') ...
            / max(norm(theta_reference, 'fro'), eps);

        field_covariance = K{mode} ...
            + theta{mode, epsilon_index}.' ...
            * theta{mode, epsilon_index};
        average_jacobian = population_tanh_jacobian( ...
            field_covariance, config.denoiser, ...
            absolute_tolerance, relative_tolerance);
        next_overlap = theta{mode, epsilon_index} * average_jacobian;
        next_by_mode(epsilon_index, mode) = norm(next_overlap, 'fro');
    end
end

[epsilon_next, dominant_mode] = max(next_by_mode, [], 2);
power_ratio = epsilon_next ./ epsilons.^target_exponent;
local_slope = diff(log(epsilon_next)) ./ diff(log(epsilons));
local_slope_to_next = [local_slope; NaN];

fit_mask = epsilons >= double(config.fit_min_epsilon) ...
    & epsilons <= double(config.fit_max_epsilon);
if sum(fit_mask) < 3
    error('At least three epsilon values must lie in the fit window.');
end
fit_coefficients = polyfit( ...
    log(epsilons(fit_mask)), log(epsilon_next(fit_mask)), 1);
fit_slope = fit_coefficients(1);
observed_log_next = log(epsilon_next(fit_mask));
fitted_log_next = polyval(fit_coefficients, log(epsilons(fit_mask)));
fit_r_squared = 1 - sum((observed_log_next - fitted_log_next).^2) ...
    / sum((observed_log_next - mean(observed_log_next)).^2);
fit_ratio_min = min(power_ratio(fit_mask));
fit_ratio_max = max(power_ratio(fit_mask));
fit_ratio_relative_variation = ...
    (fit_ratio_max - fit_ratio_min) / ratio_limit;
smallest_ratio_relative_error = ...
    abs(power_ratio(1) - ratio_limit) / ratio_limit;
max_homogeneity_error = max(homogeneity_error, [], 'all');
passed = abs(fit_slope - target_exponent) ...
    <= double(config.slope_tolerance) ...
    && min_k_eigenvalue > double(config.positivity_tolerance) ...
    && max_homogeneity_error < 1e-12;

point_table = table( ...
    epsilons, epsilon_next, power_ratio, local_slope_to_next, ...
    dominant_mode, next_by_mode(:, 1), next_by_mode(:, 2), ...
    next_by_mode(:, 3), ...
    'VariableNames', {'epsilon_0', 'epsilon_1', ...
    'epsilon_1_over_epsilon_0_squared', ...
    'local_log_log_slope_to_next', 'dominant_mode', ...
    'mode_1_epsilon_1', 'mode_2_epsilon_1', 'mode_3_epsilon_1'});
summary_table = table( ...
    N, d, target_exponent, fit_slope, fit_r_squared, ratio_limit, ...
    fit_ratio_min, fit_ratio_max, fit_ratio_relative_variation, ...
    smallest_ratio_relative_error, min_k_eigenvalue, ...
    dominant_mode_at_limit, max_homogeneity_error, ...
    double(config.fit_min_epsilon), double(config.fit_max_epsilon), ...
    double(config.slope_tolerance), passed, ...
    'VariableNames', {'mode_count', 'channel_dimension', ...
    'target_exponent', 'fit_slope', 'fit_r_squared', ...
    'population_ratio_limit', 'fit_ratio_min', 'fit_ratio_max', ...
    'fit_ratio_relative_variation', ...
    'smallest_epsilon_ratio_relative_error', ...
    'min_k_eigenvalue', 'dominant_mode_at_limit', ...
    'max_core_homogeneity_error', 'fit_min_epsilon', ...
    'fit_max_epsilon', 'slope_tolerance', 'passed'});

writetable(point_table, fullfile(table_dir, ...
    ['local_stability_', tag, '.csv']));
writetable(summary_table, fullfile(table_dir, ...
    ['local_stability_summary_', tag, '.csv']));
copyfile(source_config_path, fullfile(raw_dir, ...
    ['config_local_stability_', tag, '.json']));

outputs.config = config;
outputs.beta = beta;
outputs.core = core;
outputs.H = H;
outputs.K = K;
outputs.theta_unit = theta_unit;
outputs.theta = theta;
outputs.next_by_mode = next_by_mode;
outputs.limit_next_by_mode = limit_next;
outputs.homogeneity_error = homogeneity_error;
outputs.points = point_table;
outputs.summary = summary_table;
save(fullfile(raw_dir, ['local_stability_', tag, '.mat']), ...
    'outputs', 'config', 'config_path', '-v7.3');

plot_local_stability(point_table, summary_table, figure_dir, tag);

fprintf('Population local-stability calculation\n');
fprintf('  N=%d, d=%d, mode ratios=%g:%g:%g\n', ...
    N, d, mode_ratios);
fprintf('  gamma=%.6g, nu=%.6g\n', ...
    double(config.core.gamma), double(config.nu));
fprintf('  fit slope=%.10f (target %d), R^2=%.10f\n', ...
    fit_slope, target_exponent, fit_r_squared);
fprintf('  limit epsilon_1/epsilon_0^2=%.10f\n', ratio_limit);
fprintf('  fit-window ratio=[%.10f, %.10f], relative variation=%.3e\n', ...
    fit_ratio_min, fit_ratio_max, fit_ratio_relative_variation);
fprintf('  min lambda_min(K_n)=%.10f\n', min_k_eigenvalue);
fprintf('  passed=%d\n', passed);
disp(summary_table);
if ~passed
    error('Local-stability numerical checks failed.');
end
end

function average_jacobian = population_tanh_jacobian( ...
    covariance, denoiser, absolute_tolerance, relative_tolerance)
if ~strcmpi(denoiser.type, 'tanh')
    error('The deterministic population calculation requires tanh.');
end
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
        integrand, -Inf, Inf, ...
        'AbsTol', absolute_tolerance, ...
        'RelTol', relative_tolerance);
end
average_jacobian = weight * diag(mean_slopes);
end

function plot_local_stability(points, summary, figure_dir, tag)
color_data = [0.00, 0.45, 0.70];
color_reference = [0.85, 0.33, 0.10];
figure_handle = figure('Visible', 'off', 'Color', 'w', ...
    'Position', [100, 100, 980, 390]);
layout = tiledlayout(1, 2, ...
    'TileSpacing', 'compact', 'Padding', 'compact');

nexttile;
loglog(points.epsilon_0, points.epsilon_1, 'o-', ...
    'Color', color_data, 'MarkerFaceColor', color_data, ...
    'LineWidth', 1.4);
hold on;
quadratic_guide = summary.population_ratio_limit ...
    * points.epsilon_0.^summary.target_exponent;
loglog(points.epsilon_0, quadratic_guide, '--', ...
    'Color', color_reference, 'LineWidth', 1.4);
hold off;
grid on;
xlabel('\epsilon_0');
ylabel('\epsilon_1');
legend('Population SE map', ...
    'C_0 \epsilon_0^2', 'Location', 'northwest');
title(sprintf('(a) Local slope: %.3f', summary.fit_slope));

nexttile;
semilogx(points.epsilon_0, ...
    points.epsilon_1_over_epsilon_0_squared, 'o-', ...
    'Color', color_data, 'MarkerFaceColor', color_data, ...
    'LineWidth', 1.4);
hold on;
yline(summary.population_ratio_limit, '--', ...
    'Color', color_reference, 'LineWidth', 1.4);
xline(summary.fit_min_epsilon, ':', ...
    'Color', [0.35, 0.35, 0.35], 'LineWidth', 1.0);
xline(summary.fit_max_epsilon, ':', ...
    'Color', [0.35, 0.35, 0.35], 'LineWidth', 1.0);
hold off;
grid on;
xlabel('\epsilon_0');
ylabel('\epsilon_1 / \epsilon_0^2');
legend('Population ratio', 'Zero-overlap limit', ...
    'Fit window', 'Location', 'southwest');
title(sprintf('(b) C_0 = %.3f', ...
    summary.population_ratio_limit));

set(findall(layout, '-property', 'FontName'), 'FontName', 'Helvetica');
set(findall(layout, '-property', 'FontSize'), 'FontSize', 9.5);
exportgraphics(figure_handle, fullfile(figure_dir, ...
    ['local_stability_', tag, '.pdf']), 'ContentType', 'vector');
exportgraphics(figure_handle, fullfile(figure_dir, ...
    ['local_stability_', tag, '.png']), 'Resolution', 220);
close(figure_handle);
end

function validate_local_config(config)
required = {'name', 'mode_ratios', 'nu', 'channel_dimension', ...
    'core', 'denoiser', 'epsilons', 'fit_min_epsilon', ...
    'fit_max_epsilon', 'integration_absolute_tolerance', ...
    'integration_relative_tolerance', 'slope_tolerance', ...
    'positivity_tolerance'};
for index = 1:numel(required)
    if ~isfield(config, required{index})
        error('Missing local-stability field: %s', required{index});
    end
end
if numel(config.mode_ratios) ~= 3
    error('This configured mixed-core experiment requires three modes.');
end
if config.channel_dimension ~= 2
    error('This configured mixed-core experiment requires d=2.');
end
if any(config.mode_ratios <= 0) || config.nu <= 0
    error('mode_ratios and nu must be positive.');
end
epsilons = double(config.epsilons(:));
if any(epsilons <= 0) || any(diff(epsilons) <= 0)
    error('epsilons must be positive and strictly increasing.');
end
if config.fit_min_epsilon < min(epsilons) ...
        || config.fit_max_epsilon > max(epsilons) ...
        || config.fit_min_epsilon >= config.fit_max_epsilon
    error('The fit window is invalid for the configured epsilon grid.');
end
end
