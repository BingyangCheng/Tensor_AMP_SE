function ranking = search_reaction_setting(config_path)
%SEARCH_REACTION_SETTING Select a nondegenerate horizon-five ablation.

if nargin < 1
    config_path = fullfile('configs', 'reaction_search.json');
end
[search, source_config_path] = iclrexp.load_config(config_path);
config_path = iclrexp.portable_config_path(source_config_path);
root_dir = iclrexp.repository_root();
raw_dir = fullfile(root_dir, 'results', 'raw');
table_dir = fullfile(root_dir, 'results', 'tables');
if ~isfolder(raw_dir), mkdir(raw_dir); end
if ~isfolder(table_dir), mkdir(table_dir); end

dimensions = double(search.dimensions(:).');
T = double(search.horizon);
seeds = double(search.seeds(:));
variants = cellstr(string(search.variants));
candidates = search.candidates;
rows = repmat(search_row_template(), numel(candidates), 1);
diagnostics = cell(numel(candidates), 1);

for candidate_index = 1:numel(candidates)
    candidate = candidates(candidate_index);
    core = iclrexp.make_core('mixed', [2, 2, 2], candidate.gamma);
    se = iclrexp.run_se(dimensions, core, candidate.nu, ...
        candidate.initialization, candidate.denoiser, T, ...
        search.se_samples, search.se_seed + candidate_index - 1, false);
    field_by_seed = zeros(numel(seeds), numel(variants));
    trajectory_by_seed = zeros(numel(seeds), numel(variants));
    absolute_by_seed = zeros(numel(seeds), numel(variants));
    for seed_index = 1:numel(seeds)
        instance = iclrexp.make_instance(dimensions, core, candidate.nu, ...
            candidate.initialization, seeds(seed_index));
        for variant_index = 1:numel(variants)
            amp = iclrexp.run_amp(instance, candidate.denoiser, ...
                T, variants{variant_index});
            [field_by_seed(seed_index, variant_index), ...
                trajectory_by_seed(seed_index, variant_index), ...
                absolute_by_seed(seed_index, variant_index)] = ...
                reaction_errors(amp, instance, se, T);
        end
    end

    mixed_field = mean(field_by_seed(:, 1));
    wrong_field = min(mean(field_by_seed(:, 2:end), 1));
    mixed_trajectory = mean(trajectory_by_seed(:, 1));
    wrong_trajectory = min(mean(trajectory_by_seed(:, 2:end), 1));
    rows(candidate_index).candidate_index = candidate_index;
    rows(candidate_index).label = string(candidate.label);
    rows(candidate_index).nu = double(candidate.nu);
    rows(candidate_index).gamma = double(candidate.gamma);
    rows(candidate_index).terminal_k_scale = terminal_k_scale(se, T);
    rows(candidate_index).mixed_normalized_field = mixed_field;
    rows(candidate_index).best_wrong_normalized_field = wrong_field;
    rows(candidate_index).field_separation_ratio = ...
        wrong_field / max(mixed_field, eps);
    rows(candidate_index).mixed_trajectory_error = mixed_trajectory;
    rows(candidate_index).best_wrong_trajectory_error = wrong_trajectory;
    rows(candidate_index).trajectory_separation_ratio = ...
        wrong_trajectory / max(mixed_trajectory, eps);
    rows(candidate_index).mixed_absolute_field = ...
        mean(absolute_by_seed(:, 1));
    diagnostics{candidate_index}.field_by_seed = field_by_seed;
    diagnostics{candidate_index}.trajectory_by_seed = trajectory_by_seed;
    diagnostics{candidate_index}.absolute_by_seed = absolute_by_seed;
    fprintf('  %-28s K_T %.3g, field ratio %.2f, trajectory %.2f\n', ...
        candidate.label, rows(candidate_index).terminal_k_scale, ...
        rows(candidate_index).field_separation_ratio, ...
        rows(candidate_index).trajectory_separation_ratio);
end

ranking = struct2table(rows);
eligible = ranking.terminal_k_scale >= 0.25 ...
    & ranking.field_separation_ratio > 1 ...
    & ranking.trajectory_separation_ratio > 1;
ranking.eligible = eligible;
ranking = sortrows(ranking, ...
    {'eligible', 'field_separation_ratio', 'terminal_k_scale'}, ...
    {'descend', 'descend', 'descend'});
ranking.rank = (1:height(ranking)).';
ranking = movevars(ranking, 'rank', 'Before', 1);
writetable(ranking, fullfile(table_dir, 'reaction_search.csv'));

selected_index = ranking.candidate_index(1);
selected = candidates(selected_index);
selected.search_config = config_path;
selected.field_separation_ratio = ranking.field_separation_ratio(1);
selected.trajectory_separation_ratio = ...
    ranking.trajectory_separation_ratio(1);
selected.terminal_k_scale = ranking.terminal_k_scale(1);
selected_path = fullfile(raw_dir, 'reaction_search_selected.json');
file_id = fopen(selected_path, 'w');
cleaner = onCleanup(@() fclose(file_id));
fprintf(file_id, '%s\n', jsonencode(selected, 'PrettyPrint', true));
save(fullfile(raw_dir, 'reaction_search.mat'), ...
    'ranking', 'diagnostics', 'search', 'config_path', 'selected', '-v7.3');
disp(ranking);
fprintf('Selected candidate: %s\n', selected.label);
end

function [field_error, trajectory_error, absolute_error] = ...
    reaction_errors(amp, instance, se, T)
field_values = zeros(T * 3, 1);
trajectory_values = zeros(T * 3, 1);
absolute_values = zeros(T * 3, 1);
cursor = 0;
for t = 1:T
    for mode = 1:3
        cursor = cursor + 1;
        mode_size = instance.dimensions(mode);
        residual = amp.residual{mode, t + 1};
        previous = amp.residual{mode, t};
        expected_current = se.K{mode, t + 1, t + 1};
        expected_previous = se.K{mode, t, t};
        expected_lag = se.K{mode, t, t + 1};
        planted_covariance = instance.planted{mode}.' ...
            * instance.planted{mode} / mode_size;
        mean_component = norm(mean(residual, 1), 2) ...
            / sqrt(max(trace(expected_current), eps));
        planted_absolute = norm(instance.planted{mode}.' ...
            * residual / mode_size, 'fro');
        planted_component = planted_absolute / sqrt(max( ...
            norm(planted_covariance, 'fro') ...
            * norm(expected_current, 'fro'), eps));
        current_absolute = norm(residual.' * residual / mode_size ...
            - expected_current, 'fro');
        current_component = current_absolute ...
            / max(norm(expected_current, 'fro'), eps);
        lag_absolute = norm(previous.' * residual / mode_size ...
            - expected_lag, 'fro');
        lag_component = lag_absolute / sqrt(max( ...
            norm(expected_previous, 'fro') ...
            * norm(expected_current, 'fro'), eps));
        field_values(cursor) = sqrt(mean([ ...
            mean_component, planted_component, ...
            current_component, lag_component].^2));
        trajectory_values(cursor) = mean([ ...
            norm(amp.M{mode, t + 1} - se.M{mode, t + 1}, 'fro'), ...
            norm(amp.Q{mode, t + 1, t + 1} ...
            - se.Q{mode, t + 1, t + 1}, 'fro')]);
        absolute_values(cursor) = sqrt( ...
            planted_absolute^2 + current_absolute^2 + lag_absolute^2);
    end
end
field_error = mean(field_values);
trajectory_error = mean(trajectory_values);
absolute_error = mean(absolute_values);
end

function value = terminal_k_scale(se, T)
values = zeros(3, 1);
for mode = 1:3
    values(mode) = norm(se.K{mode, T + 1, T + 1}, 'fro');
end
value = mean(values);
end

function row = search_row_template()
row = struct( ...
    'candidate_index', 0, 'label', "", 'nu', 0, 'gamma', 0, ...
    'terminal_k_scale', 0, ...
    'mixed_normalized_field', 0, ...
    'best_wrong_normalized_field', 0, ...
    'field_separation_ratio', 0, ...
    'mixed_trajectory_error', 0, ...
    'best_wrong_trajectory_error', 0, ...
    'trajectory_separation_ratio', 0, ...
    'mixed_absolute_field', 0);
end
