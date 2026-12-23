function paper = summarize_amino_results(tag)
%SUMMARIZE_AMINO_RESULTS Reconstruct the manuscript table from all paired runs.
if nargin < 1, tag = 'shared_stop'; end
assert(~isempty(regexp(tag, '^[a-zA-Z0-9_]+$', 'once')), 'Invalid result tag.');
folder = fullfile(iclrexp.repository_root(), 'results', 'tables');
results = readtable(fullfile(folder, ['amino_seed_', tag, '.csv']), 'TextType', 'string');
candidates = readtable(fullfile(folder, ['amino_candidates_', tag, '.csv']), 'TextType', 'string');
assert(all(results.status == "ok") && all(candidates.status == "ok"), ...
    'Do not report a successful subset of required realizations.');
assert(all(candidates.stop_verified) && all(candidates.converged), ...
    'Not every candidate reached the shared stopping criterion.');
records = {};
for snr = unique(results.snr_db).'
    for method = ["CP-AMP", "CP-ALS"]
        subset = results(results.snr_db == snr & results.method == method, :);
        assert(~isempty(subset));
        for k = 1:height(subset)
            starts = candidates(candidates.snr_db == snr & ...
                candidates.noise_seed == subset.noise_seed(k) & candidates.method == method, :);
            assert(height(starts) == 2);
            assert(abs(subset.runtime_seconds(k) - sum(starts.runtime_seconds)) < 1e-12);
            assert(subset.total_iterations(k) == sum(starts.iterations));
            assert(subset.noisy_nrmse(k) == min(starts.noisy_nrmse));
        end
        row = struct('snr_db', snr, 'method', method, 'n', height(subset), ...
            'nmse_mean', mean(subset.clean_nrmse.^2), 'nmse_sd', std(subset.clean_nrmse.^2), ...
            'correlation_mean', mean(subset.mean_abs_concentration_correlation), ...
            'correlation_sd', std(subset.mean_abs_concentration_correlation), ...
            'runtime_mean', mean(subset.runtime_seconds), 'runtime_sd', std(subset.runtime_seconds), ...
            'total_iterations_mean', mean(subset.total_iterations), ...
            'total_iterations_sd', std(subset.total_iterations));
        records{end + 1, 1} = row; %#ok<AGROW>
    end
end
keys = {'snr_db', 'noise_seed', 'initialization_seed'};
amp = sortrows(candidates(candidates.method == "CP-AMP", :), keys);
als = sortrows(candidates(candidates.method == "CP-ALS", :), keys);
assert(isequal(amp(:, keys), als(:, keys)) && ...
    isequal(amp.initial_factor_checksum, als.initial_factor_checksum));
paper = struct2table(vertcat(records{:}));
writetable(paper, fullfile(folder, ['amino_', tag, '_paper_summary.csv']));
disp(paper);
end
