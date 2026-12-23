function results = run_hooi_comparison(source)
%RUN_HOOI_COMPARISON Paired tensor NMSE for Table 3, with two Tucker starts.
% Default: reuse the frozen readouts. 'results' uses a local fit instead.
if nargin < 1, source = 'reference_results'; end
assert(ismember(string(source), ["reference_results","results"]), 'Unknown readout source.');
toolbox = getenv('TENSOR_TOOLBOX_PATH');
if ~isempty(toolbox), addpath(toolbox, '-begin'); end
assert(~isempty(which('tucker_als')) && ~isempty(which('tensor')), ...
    'Install Tensor Toolbox and set TENSOR_TOOLBOX_PATH. See docs/THIRD_PARTY.md.');
root = iclrexp.repository_root();
folder = fullfile(root, source, 'low_nu_history_readout');
plan = jsondecode(fileread(fullfile(folder, 'configuration.json')));
dims = plan.dimensions(end, :);
core = iclrexp.make_core('mixed', plan.channel_dimensions, plan.gamma);
init = struct('type', 'mismatched', 'mix', plan.mix, 'noise_scale', plan.initial_noise_scale);
previous = rng;
cleanup = onCleanup(@() rng(previous));
rows = cell(numel(plan.finite_seeds), numel(plan.noises));
for i = 1:numel(plan.noises)
    nu = plan.noises(i);
    group = fullfile(folder, sprintf('noise_%03d', round(100 * nu)));
    config = jsondecode(fileread(fullfile(group, 'configuration.json')));
    selection = jsondecode(fileread(fullfile(group, 'selection.json')));
    methods = jsondecode(fileread(fullfile(group, 'frozen_readouts.json')));
    chosen = selection.overall_index;
    assert(config.nu == nu && strcmp(methods(chosen).feature, 'full_history') && ...
        strcmp(methods(2).name, 'calibrated_initial'), 'Unexpected readout selection.');
    for j = 1:numel(plan.finite_seeds)
        seed = plan.finite_seeds(j);
        % Both Tucker fits and AMP see the same noisy tensor.
        inst = iclrexp.make_instance(dims, core, nu, init, seed);
        amp = iclrexp.run_amp(inst, config.denoiser, plan.horizon, 'mixed');
        initial = cell(3, 1);
        history = cell(3, 1);
        warm = cell(3, 1);
        for n = 1:3
            x = inst.initial{n};
            initial{n} = x * squeeze(methods(2).weights(n, :, :));
            history{n} = [x, amp.B{n, :}] * squeeze(methods(chosen).weights(n, :, :));
            [warm{n}, ~] = qr(x, 0);
        end
        energy = sum(inst.signal.^2, 'all');
        nmse = @(estimate) sum((estimate - inst.signal).^2, 'all') / energy;
        observation = tensor(inst.observation);
        [spectral, spec_steps] = fit_hooi(observation, 'nvecs', seed);
        [informed, warm_steps] = fit_hooi(observation, warm, seed);
        rows{j, i} = table(nu, seed, chosen, ...
            nmse(iclrexp.tensor_from_factors(initial, core)), ...
            nmse(iclrexp.tensor_from_factors(history, core)), ...
            nmse(spectral), nmse(informed), spec_steps, warm_steps, ...
            'VariableNames', {'nu','seed','history_index','calibrated_init', ...
            'full_history','hooi_spectral','hooi_warm','spec_sweeps','warm_sweeps'});
    end
    fprintf('HOOI nu=%g, %d paired instances\n', nu, numel(plan.finite_seeds));
end
results = vertcat(rows{:});
out = fullfile(root, 'results', 'tables');
if ~isfolder(out), mkdir(out); end
writetable(results, fullfile(out, 'hooi_seeds.csv'));
end

function [prediction, sweeps] = fit_hooi(observation, start, seed)
% Tensor Toolbox 2.5 reports sweep numbers only in its progress output.
rng(seed, 'twister');
trace = evalc(['estimate = tucker_als(observation, [2 2 2], ''init'', start, ' ...
    '''tol'', 1e-6, ''maxiters'', 100, ''printitn'', 1);']);
steps = regexp(trace, 'Iter\s+(\d+):', 'tokens');
assert(~isempty(steps), 'Unrecognized tucker_als output. See docs/THIRD_PARTY.md.');
sweeps = str2double(steps{end}{1});
prediction = double(estimate);
end
