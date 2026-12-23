function [model, output] = cp_als_shared_stop(data, rank, initial, stopping)
%CP_ALS_SHARED_STOP Standard ALS with reconstruction-change stopping.
% Independent implementation of the normal equations, using Tensor Toolbox
% for MTTKRP and tensor representation. The sweep normalization matches the
% Tensor Toolbox 2.5 convention used in the paper; no toolbox source is bundled.
factors = initial;
mode_count = ndims(data);
assert(numel(factors) == mode_count && ...
    all(cellfun(@(factor) size(factor, 2) == rank, factors)), ...
    'Initial factors must have the requested rank in every mode.');
previous = initial;
changes = nan(stopping.max_iters, 1);
converged = false;
for sweep = 1:stopping.max_iters
    for mode = 1:mode_count
        complement = setdiff(1:mode_count, mode);
        normal_matrix = ones(rank);
        for other = complement
            normal_matrix = normal_matrix .* (factors{other}.' * factors{other});
        end
        right_hand_side = mttkrp(data, factors, mode);
        unnormalized = (normal_matrix \ right_hand_side.').';
        if sweep == 1
            weights = sqrt(sum(unnormalized.^2, 1));
        else
            weights = max(max(unnormalized, [], 1), 1);
        end
        factors{mode} = full(unnormalized * spdiags(1 ./ weights(:), 0, rank, rank));
    end
    reconstruction = factors;
    reconstruction{1} = reconstruction{1} * diag(weights);
    assert(all(cellfun(@(factor) all(isfinite(factor), 'all'), reconstruction)), ...
        'Non-finite ALS iterate.');
    if sweep == 1
        changes(sweep) = inf;
    else
        changes(sweep) = cp_relative_reconstruction_change( ...
            reconstruction, previous, 1, stopping.denominator_floor);
    end
    converged = sweep >= stopping.min_iters && changes(sweep) <= stopping.tol_sq;
    if converged || sweep == stopping.max_iters
        break;
    end
    previous = reconstruction;
end
model = fixsigns(arrange(ktensor(weights(:), factors)));
output = struct('iters', sweep, 'converged', converged, ...
    'relative_change_sq_history', changes(1:sweep), 'previous_factors', {previous});
end
