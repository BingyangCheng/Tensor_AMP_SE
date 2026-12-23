function result = run_amp(instance, denoiser, horizon, reaction_variant)
%RUN_AMP Run the theorem-aligned synchronous empirical recursion.

N = numel(instance.dimensions);
T = double(horizon);
core = instance.core;
v_I = instance.noise_variance;
reaction_variant = lower(string(reaction_variant));
allowed_variants = ["mixed", "current", "diagonal", ...
    "current_diagonal", "none"];
if ~any(reaction_variant == allowed_variants)
    error('Unknown reaction variant: %s', reaction_variant);
end
use_current_covariance = reaction_variant == "current" ...
    || reaction_variant == "current_diagonal";
use_diagonal_reaction = reaction_variant == "diagonal" ...
    || reaction_variant == "current_diagonal";
alpha = zeros(N, 1);
for mode = 1:N
    alpha(mode) = prod(instance.dimensions((1:N) ~= mode)) / v_I;
end

X = cell(N, T + 2);
B = cell(N, T + 1);
residual = cell(N, T + 1);
M = cell(N, T + 2);
Q = cell(N, T + 2, T + 2);
S = cell(N, T + 1);
Theta = cell(N, T + 1);
K = cell(N, T + 1, T + 1);
Omega = cell(N, T + 1);
J = cell(N, T + 2);

for mode = 1:N
    X{mode, 1} = instance.initial{mode};
end

for t = 0:T
    current = X(:, t + 1);
    for mode = 1:N
        M{mode, t + 1} = instance.planted{mode}.' * current{mode} ...
            / instance.dimensions(mode);
        for s = 0:t
            Q{mode, s + 1, t + 1} = X{mode, s + 1}.' * current{mode} ...
                / instance.dimensions(mode);
            Q{mode, t + 1, s + 1} = Q{mode, s + 1, t + 1}.';
        end
    end

    current_covariances = cell(N, 1);
    for mode = 1:N
        current_covariances{mode} = Q{mode, t + 1, t + 1};
    end

    for mode = 1:N
        Theta{mode, t + 1} = iclrexp.core_map( ...
            core, M(:, t + 1), mode, alpha(mode));
        S{mode, t + 1} = iclrexp.core_map( ...
            core, current_covariances, mode, alpha(mode));
        K{mode, t + 1, t + 1} = S{mode, t + 1};
    end

    if t > 0
        mixed_covariances = cell(N, 1);
        for mode = 1:N
            mixed_covariances{mode} = Q{mode, t, t + 1};
        end
    end

    for output_mode = 1:N
        output_dimension = size(current{output_mode}, 2);
        reaction = zeros(output_dimension);
        if t > 0 && reaction_variant ~= "none"
            if use_current_covariance
                reaction_arguments = current_covariances;
            else
                reaction_arguments = mixed_covariances;
            end
            for input_mode = 1:N
                if input_mode ~= output_mode
                    reaction = reaction + iclrexp.core_derivative( ...
                        core, reaction_arguments, output_mode, input_mode, ...
                        J{input_mode, t + 1}, alpha(output_mode));
                end
            end
            if use_diagonal_reaction
                reaction = diag(diag(reaction));
            end
        end
        Omega{output_mode, t + 1} = reaction;

        data_field = iclrexp.mode_field(instance.observation, current, core, ...
            output_mode, v_I);
        if t == 0
            reaction_field = zeros(size(data_field));
        else
            reaction_field = X{output_mode, t} * reaction;
        end
        B{output_mode, t + 1} = data_field - reaction_field;
        residual{output_mode, t + 1} = B{output_mode, t + 1} ...
            - instance.planted{output_mode} * Theta{output_mode, t + 1};
    end

    for mode = 1:N
        [X{mode, t + 2}, J{mode, t + 2}] = iclrexp.denoise_rows( ...
            B{mode, t + 1}, S{mode, t + 1}, ...
            iclrexp.mode_config(iclrexp.iteration_config(denoiser, t), mode));
    end
end

for mode = 1:N
    M{mode, T + 2} = instance.planted{mode}.' * X{mode, T + 2} ...
        / instance.dimensions(mode);
    for s = 0:(T + 1)
        Q{mode, s + 1, T + 2} = X{mode, s + 1}.' * X{mode, T + 2} ...
            / instance.dimensions(mode);
        Q{mode, T + 2, s + 1} = Q{mode, s + 1, T + 2}.';
    end
end

MuA = cell(N, 1);
MuX = cell(N, T + 2);
SigmaA = cell(N, 1);
for mode = 1:N
    planted_rows = instance.planted{mode};
    MuA{mode} = mean(planted_rows, 1);
    centered_planted = planted_rows - MuA{mode};
    SigmaA{mode} = centered_planted.' * centered_planted ...
        / instance.dimensions(mode);
    for layer = 0:(T + 1)
        MuX{mode, layer + 1} = mean(X{mode, layer + 1}, 1);
    end
end

result.reaction_variant = char(reaction_variant);
result.alpha = alpha;
result.X = X;
result.B = B;
result.residual = residual;
result.M = M;
result.Q = Q;
result.S = S;
result.Theta = Theta;
result.K = K;
result.Omega = Omega;
result.J = J;
result.MuA = MuA;
result.MuX = MuX;
result.SigmaA = SigmaA;
end
