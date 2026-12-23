function ranking = search_augmented_setting(config_path)
%SEARCH_AUGMENTED_SETTING Select a reproducible off-Nishimori stress test.

if nargin < 1
    config_path = fullfile('configs', 'augmented_search.json');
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
candidates = search.candidates;
candidate_count = numel(candidates);
rows = repmat(search_row_template(), candidate_count, 1);
diagnostics = cell(candidate_count, 1);

for candidate_index = 1:candidate_count
    candidate = candidates(candidate_index);
    core = iclrexp.make_core('mixed', [2, 2, 2], ...
        double(candidate.gamma));
    se_full = iclrexp.run_se(dimensions, core, candidate.nu, ...
        candidate.initialization, candidate.denoiser, T, ...
        search.se_samples, search.se_seed + candidate_index - 1, false);
    se_reduced = iclrexp.run_se(dimensions, core, candidate.nu, ...
        candidate.initialization, candidate.denoiser, T, ...
        search.se_samples, search.se_seed + candidate_index - 1, true);

    full_by_seed = zeros(numel(seeds), 1);
    reduced_by_seed = zeros(numel(seeds), 1);
    terminal_empirical = zeros(numel(seeds), 1);
    for seed_index = 1:numel(seeds)
        instance = iclrexp.make_instance(dimensions, core, candidate.nu, ...
            candidate.initialization, seeds(seed_index));
        amp = iclrexp.run_amp(instance, candidate.denoiser, T, 'mixed');
        [full_by_seed(seed_index), reduced_by_seed(seed_index)] = ...
            trajectory_errors(amp, se_full, se_reduced, T);
        terminal_empirical(seed_index) = terminal_overlap(amp, T);
    end

    full_error = mean(full_by_seed);
    reduced_error = mean(reduced_by_seed);
    rows(candidate_index).candidate_index = candidate_index;
    rows(candidate_index).label = string(candidate.label);
    rows(candidate_index).nu = double(candidate.nu);
    rows(candidate_index).gamma = double(candidate.gamma);
    rows(candidate_index).full_error = full_error;
    rows(candidate_index).reduced_error = reduced_error;
    rows(candidate_index).separation_ratio = reduced_error ...
        / max(full_error, eps);
    rows(candidate_index).se_gap = se_trajectory_gap( ...
        se_full, se_reduced, T);
    rows(candidate_index).terminal_empirical_m = mean(terminal_empirical);
    rows(candidate_index).terminal_full_m = terminal_overlap(se_full, T);
    rows(candidate_index).terminal_reduced_m = ...
        terminal_overlap(se_reduced, T);
    rows(candidate_index).qualitative_terminal_gap = abs( ...
        rows(candidate_index).terminal_reduced_m ...
        - rows(candidate_index).terminal_full_m);

    diagnostics{candidate_index}.full_by_seed = full_by_seed;
    diagnostics{candidate_index}.reduced_by_seed = reduced_by_seed;
    diagnostics{candidate_index}.terminal_empirical = terminal_empirical;
    fprintf('  %-28s full %.3g, forced %.3g, ratio %.2f\n', ...
        candidate.label, full_error, reduced_error, ...
        rows(candidate_index).separation_ratio);
end

ranking = struct2table(rows);
ranking = sortrows(ranking, ...
    {'separation_ratio', 'qualitative_terminal_gap'}, {'descend', 'descend'});
ranking.rank = (1:height(ranking)).';
ranking = movevars(ranking, 'rank', 'Before', 1);
writetable(ranking, fullfile(table_dir, 'augmented_search.csv'));

selected_index = ranking.candidate_index(1);
selected = candidates(selected_index);
selected.search_config = config_path;
selected.search_score = ranking.separation_ratio(1);
selected.search_full_error = ranking.full_error(1);
selected.search_reduced_error = ranking.reduced_error(1);
selected_json = jsonencode(selected, 'PrettyPrint', true);
selected_path = fullfile(raw_dir, 'augmented_search_selected.json');
file_id = fopen(selected_path, 'w');
cleaner = onCleanup(@() fclose(file_id));
fprintf(file_id, '%s\n', selected_json);

save(fullfile(raw_dir, 'augmented_search.mat'), ...
    'ranking', 'diagnostics', 'search', 'config_path', 'selected', '-v7.3');
disp(ranking);
fprintf('Selected candidate: %s\n', selected.label);
end

function [full_error, reduced_error] = trajectory_errors( ...
    amp, se_full, se_reduced, T)
full_values = [];
reduced_values = [];
for t = 0:T
    for mode = 1:3
        empirical = {amp.M{mode, t + 1}, ...
            amp.Q{mode, t + 1, t + 1}, ...
            amp.Theta{mode, t + 1}, amp.S{mode, t + 1}};
        target_full = {se_full.M{mode, t + 1}, ...
            se_full.Q{mode, t + 1, t + 1}, ...
            se_full.Theta{mode, t + 1}, ...
            se_full.K{mode, t + 1, t + 1}};
        target_reduced = {se_reduced.M{mode, t + 1}, ...
            se_reduced.Q{mode, t + 1, t + 1}, ...
            se_reduced.Theta{mode, t + 1}, ...
            se_reduced.K{mode, t + 1, t + 1}};
        for component = 1:numel(empirical)
            common_scale = max([norm(target_full{component}, 'fro'), ...
                norm(target_reduced{component}, 'fro'), eps]);
            full_values(end + 1) = norm( ...
                empirical{component} - target_full{component}, 'fro') ...
                / common_scale; %#ok<AGROW>
            reduced_values(end + 1) = norm( ...
                empirical{component} - target_reduced{component}, 'fro') ...
                / common_scale; %#ok<AGROW>
        end
    end
end
full_error = mean(full_values);
reduced_error = mean(reduced_values);
end

function value = se_trajectory_gap(full, reduced, T)
values = [];
for t = 0:T
    for mode = 1:3
        values(end + 1) = symmetric_relative_error( ...
            full.M{mode, t + 1}, reduced.M{mode, t + 1}); %#ok<AGROW>
        values(end + 1) = symmetric_relative_error( ...
            full.Q{mode, t + 1, t + 1}, ...
            reduced.Q{mode, t + 1, t + 1}); %#ok<AGROW>
    end
end
value = mean(values);
end

function value = terminal_overlap(result, T)
values = zeros(3, 1);
for mode = 1:3
    values(mode) = norm(result.M{mode, T + 1}, 'fro');
end
value = mean(values);
end

function value = symmetric_relative_error(first, second)
value = norm(first - second, 'fro') ...
    / max([norm(first, 'fro'), norm(second, 'fro'), eps]);
end

function row = search_row_template()
row = struct( ...
    'candidate_index', 0, 'label', "", 'nu', 0, 'gamma', 0, ...
    'full_error', 0, 'reduced_error', 0, 'separation_ratio', 0, ...
    'se_gap', 0, 'terminal_empirical_m', 0, 'terminal_full_m', 0, ...
    'terminal_reduced_m', 0, 'qualitative_terminal_gap', 0);
end
