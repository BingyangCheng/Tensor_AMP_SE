function result = run_se(dimensions, core, nu, initialization, denoiser, horizon, sample_count, seed, force_m_equals_q)
%RUN_SE Monte Carlo evaluation of the joint-history state-evolution recursion.

rng(double(seed), 'twister');
dimensions = double(dimensions(:).');
N = numel(dimensions);
T = double(horizon);
core_dimensions = size(core);
core_dimensions(end + 1:N) = 1;
geometric_size = prod(dimensions)^(1 / N);
beta = geometric_size ./ (double(nu) * dimensions(:));

A = cell(N, 1);
X = cell(N, T + 2);
U = cell(N, T + 1);
B = cell(N, T + 1);
M = cell(N, T + 2);
Q = cell(N, T + 2, T + 2);
Theta = cell(N, T + 1);
K = cell(N, T + 1, T + 1);
J = cell(N, T + 2);
Omega = cell(N, T + 1);

for mode = 1:N
    A{mode} = randn(sample_count, core_dimensions(mode));
    X{mode, 1} = iclrexp.sample_initial_rows(A{mode}, ...
        iclrexp.mode_config(initialization, mode));
end

for t = 0:T
    for mode = 1:N
        M{mode, t + 1} = A{mode}.' * X{mode, t + 1} / sample_count;
        for s = 0:t
            Q{mode, s + 1, t + 1} = X{mode, s + 1}.' * X{mode, t + 1} ...
                / sample_count;
            Q{mode, t + 1, s + 1} = Q{mode, s + 1, t + 1}.';
        end
    end

    signal_arguments = M(:, t + 1);
    if force_m_equals_q
        signal_arguments = cell(N, 1);
        for mode = 1:N
            signal_arguments{mode} = Q{mode, t + 1, t + 1};
        end
    end

    for output_mode = 1:N
        Theta{output_mode, t + 1} = iclrexp.core_map( ...
            core, signal_arguments, output_mode, beta(output_mode));
        for s = 0:t
            covariance_arguments = cell(N, 1);
            for input_mode = 1:N
                covariance_arguments{input_mode} = Q{input_mode, s + 1, t + 1};
            end
            K{output_mode, s + 1, t + 1} = iclrexp.core_map( ...
                core, covariance_arguments, output_mode, beta(output_mode));
            K{output_mode, t + 1, s + 1} = ...
                K{output_mode, s + 1, t + 1}.';
        end
    end

    for mode = 1:N
        blocks = squeeze(K(mode, 1:(t + 1), 1:(t + 1)));
        history = U(mode, 1:t);
        U{mode, t + 1} = iclrexp.sample_conditional_gaussian( ...
            history, blocks, t, sample_count, core_dimensions(mode));
        B{mode, t + 1} = A{mode} * Theta{mode, t + 1} + U{mode, t + 1};
        [X{mode, t + 2}, J{mode, t + 2}] = iclrexp.denoise_rows( ...
            B{mode, t + 1}, K{mode, t + 1, t + 1}, ...
            iclrexp.mode_config(iclrexp.iteration_config(denoiser, t), mode));
    end
end

for mode = 1:N
    M{mode, T + 2} = A{mode}.' * X{mode, T + 2} / sample_count;
    for s = 0:(T + 1)
        Q{mode, s + 1, T + 2} = X{mode, s + 1}.' * X{mode, T + 2} ...
            / sample_count;
        Q{mode, T + 2, s + 1} = Q{mode, s + 1, T + 2}.';
    end
end

MuA = cell(N, 1);
MuX = cell(N, T + 2);
SigmaA = cell(N, 1);
for mode = 1:N
    MuA{mode} = mean(A{mode}, 1);
    centered_planted = A{mode} - MuA{mode};
    SigmaA{mode} = centered_planted.' * centered_planted / sample_count;
    for layer = 0:(T + 1)
        MuX{mode, layer + 1} = mean(X{mode, layer + 1}, 1);
    end
end

for t = 0:T
    for output_mode = 1:N
        output_dimension = core_dimensions(output_mode);
        reaction = zeros(output_dimension);
        if t > 0
            mixed_arguments = cell(N, 1);
            for input_mode = 1:N
                mixed_arguments{input_mode} = Q{input_mode, t, t + 1};
            end
            for input_mode = 1:N
                if input_mode ~= output_mode
                    reaction = reaction + iclrexp.core_derivative( ...
                        core, mixed_arguments, output_mode, input_mode, ...
                        J{input_mode, t + 1}, beta(output_mode));
                end
            end
        end
        Omega{output_mode, t + 1} = reaction;
    end
end

result.force_m_equals_q = logical(force_m_equals_q);
result.sample_count = double(sample_count);
result.beta = beta;
result.A = A;
result.X = X;
result.U = U;
result.B = B;
result.M = M;
result.Q = Q;
result.Theta = Theta;
result.K = K;
result.J = J;
result.Omega = Omega;
result.MuA = MuA;
result.MuX = MuX;
result.SigmaA = SigmaA;
end
