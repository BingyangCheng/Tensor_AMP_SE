function run_equal_energy()
%RUN_EQUAL_ENERGY Compare three core shapes at fixed expected signal power (Fig. 6).
% Use the same finite seeds and MC reference schedule as Figure 1.
root = iclrexp.repository_root();
paper = iclrexp.load_config();
c = paper.finite_size;
out = fullfile(root, 'results', 'tables');
if ~isfolder(out), mkdir(out); end
previous = rng;
cleanup = onCleanup(@() rng(previous));
rows = cell(numel(c.gammas), size(c.dimension_sets, 1));
by_time = cell(size(rows));
for g = 1:numel(c.gammas)
    gamma = c.gammas(g);
    core = iclrexp.make_core('mixed', [2 2 2], gamma);
    if gamma ~= 0.7
        core = core * sqrt(3.47 / sum(core(:).^2));
    end
    for k = 1:size(c.dimension_sets, 1)
        dims = c.dimension_sets(k, :);
        seed = c.se_seed + (g - 1) * size(c.dimension_sets, 1) + k - 1;
        [target, time] = moments(iclrexp.run_se(dims, core, c.nu, c.initialization, ...
            c.denoiser, c.horizon, c.se_samples, seed, false), c.horizon);
        second = moments(iclrexp.run_se(dims, core, c.nu, c.initialization, ...
            c.denoiser, c.horizon, c.se_samples, seed + 10000, false), c.horizon);
        samples = zeros(numel(target), numel(c.seeds));
        for j = 1:numel(c.seeds)
            instance = iclrexp.make_instance(dims, core, c.nu, c.initialization, c.seeds(j));
            amp = iclrexp.run_amp(instance, c.denoiser, c.horizon, 'mixed');
            samples(:, j) = moments(amp, c.horizon);
        end
        errors = vecnorm(samples - target).' / norm(target);
        repeat = @(x) repmat(x, numel(c.seeds), 1);
        rows{g, k} = table(repeat(gamma), repeat(k), repeat(prod(dims)^(1/3)), ...
            c.seeds(:), errors, vecnorm(samples - second).' / norm(second), ...
            'VariableNames', {'gamma','size_index','I','seed','error','error_mc2'});
        % Sum these squared contributions over time before computing the scatter fraction.
        parts = cell(c.horizon + 1, 1);
        for t = 0:c.horizon
            x = samples(time == t, :);
            ref = target(time == t);
            center = mean(x, 2);
            bias2 = sum((center - ref).^2);
            scatter = mean(sum((x - center).^2, 1));
            mse = mean(sum((x - ref).^2, 1));
            parts{t+1} = table(gamma, k, t, bias2, scatter, mse, sum(ref.^2), ...
                'VariableNames', {'gamma','size_index','time','bias_squared', ...
                'scatter_squared','mse','target_energy'});
        end
        by_time{g, k} = vertcat(parts{:});
        fprintf('Equal energy, gamma=%g, size %d, mean error %.6f\n', gamma, k, mean(errors));
    end
end
rows = rows.';
by_time = by_time.';
writetable(vertcat(rows{:}), fullfile(out, 'equal_energy_seeds.csv'));
writetable(vertcat(by_time{:}), fullfile(out, 'equal_energy_time.csv'));
end

function [v, time] = moments(run, T)
% Stack M(t) and Q(s,t) in all modes for 0 <= s <= t <= T.
blocks = cell(T + 1, 1);
for t = 0:T
    current = [run.M(:, t+1), run.Q(:, 1:t+1, t+1)].';
    blocks{t+1} = cell2mat(cellfun(@(x) x(:), current(:), 'UniformOutput', false));
end
v = vertcat(blocks{:});
time = repelem((0:T).', cellfun(@numel, blocks));
end
