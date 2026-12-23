function [reactions, average_jacobians, cross_overlaps] = ...
        factorized_reactions(previous_factors, current_factors, ...
        row_jacobians, core, noise_variance)
%FACTORIZED_REACTIONS Evaluate the mode-averaged chain-rule reaction.
%
% The implementation first forms cross-time iterate overlaps and the mode
% averages of the row Jacobians, then applies the derivatives of the
% core-induced covariance map.

N = numel(current_factors);
if numel(previous_factors) ~= N || numel(row_jacobians) ~= N
    error('Factor and Jacobian tuples must have the same order.');
end
dimensions = cellfun(@(value) size(value, 1), current_factors);
cross_overlaps = cell(N, 1);
average_jacobians = cell(N, 1);
for mode = 1:N
    if ~isequal(size(previous_factors{mode}), size(current_factors{mode}))
        error('Previous and current factors must have matching sizes.');
    end
    channel_dimension = size(current_factors{mode}, 2);
    expected_size = [channel_dimension, channel_dimension, dimensions(mode)];
    actual_size = size(row_jacobians{mode});
    actual_size(end + 1:3) = 1;
    if ~isequal(actual_size(1:3), expected_size)
        error('Row Jacobians for mode %d have the wrong size.', mode);
    end
    cross_overlaps{mode} = previous_factors{mode}.' ...
        * current_factors{mode} / dimensions(mode);
    average_jacobians{mode} = mean(row_jacobians{mode}, 3);
end

reactions = cell(N, 1);
for output_mode = 1:N
    output_dimension = size(current_factors{output_mode}, 2);
    reaction = zeros(output_dimension);
    alpha = prod(dimensions((1:N) ~= output_mode)) / noise_variance;
    for input_mode = 1:N
        if input_mode == output_mode
            continue;
        end
        reaction = reaction + iclrexp.core_derivative( ...
            core, cross_overlaps, output_mode, input_mode, ...
            average_jacobians{input_mode}, alpha);
    end
    reactions{output_mode} = reaction;
end
end
