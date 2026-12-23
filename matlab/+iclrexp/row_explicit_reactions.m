function reactions = row_explicit_reactions(previous_factors, ...
        current_factors, row_jacobians, core, noise_variance)
%ROW_EXPLICIT_REACTIONS Evaluate the unfactorized ambient-index reaction.
%
% This reference implementation retains the row-specific denoiser
% Jacobians and explicitly materializes each Cartesian ambient-index
% contribution in the finite-system chain-rule reaction.  It is
% algebraically equivalent to FACTORIZED_REACTIONS for a fully observed
% tensor.

N = numel(current_factors);
if numel(previous_factors) ~= N || numel(row_jacobians) ~= N
    error('Factor and Jacobian tuples must have the same order.');
end
dimensions = cellfun(@(value) size(value, 1), current_factors);
channel_dimensions = cellfun(@(value) size(value, 2), current_factors);
core_dimensions = size(core);
core_dimensions(end + 1:N) = 1;
core_dimensions = core_dimensions(1:N);
if any(core_dimensions ~= channel_dimensions)
    error('The core and factor channel dimensions do not agree.');
end
for mode = 1:N
    if ~isequal(size(previous_factors{mode}), size(current_factors{mode}))
        error('Previous and current factors must have matching sizes.');
    end
    actual_size = size(row_jacobians{mode});
    actual_size(end + 1:3) = 1;
    expected_size = [channel_dimensions(mode), channel_dimensions(mode), ...
        dimensions(mode)];
    if ~isequal(actual_size(1:3), expected_size)
        error('Row Jacobians for mode %d have the wrong size.', mode);
    end
end

nonzero = find(core ~= 0);
subscripts = zeros(numel(nonzero), N);
for entry = 1:numel(nonzero)
    index = cell(1, N);
    [index{:}] = ind2sub(core_dimensions, nonzero(entry));
    subscripts(entry, :) = cellfun(@double, index);
end

factor_products = cell(N, 1);
jacobian_entries = cell(N, 1);
for mode = 1:N
    factor_products{mode} = cell( ...
        channel_dimensions(mode), channel_dimensions(mode));
    jacobian_entries{mode} = cell( ...
        channel_dimensions(mode), channel_dimensions(mode));
    for left_channel = 1:channel_dimensions(mode)
        for right_channel = 1:channel_dimensions(mode)
            factor_products{mode}{left_channel, right_channel} = ...
                previous_factors{mode}(:, left_channel) .* ...
                current_factors{mode}(:, right_channel);
            jacobian_entries{mode}{left_channel, right_channel} = ...
                reshape(row_jacobians{mode}( ...
                left_channel, right_channel, :), [], 1);
        end
    end
end

reactions = cell(N, 1);
for output_mode = 1:N
    reaction = zeros(channel_dimensions(output_mode));
    ambient_modes = find((1:N) ~= output_mode);
    for input_mode = ambient_modes
        for left = 1:numel(nonzero)
            left_channels = subscripts(left, :);
            for right = 1:numel(nonzero)
                right_channels = subscripts(right, :);
                local_vectors = cell(numel(ambient_modes), 1);
                for position = 1:numel(ambient_modes)
                    mode = ambient_modes(position);
                    if mode == input_mode
                        local_vectors{position} = jacobian_entries{mode}{ ...
                            left_channels(mode), right_channels(mode)};
                    else
                        local_vectors{position} = factor_products{mode}{ ...
                            left_channels(mode), right_channels(mode)};
                    end
                end
                ambient_contribution = local_vectors{1};
                for position = 2:numel(local_vectors)
                    ambient_contribution = kron( ...
                        local_vectors{position}, ambient_contribution);
                end
                row = left_channels(output_mode);
                column = right_channels(output_mode);
                reaction(row, column) = reaction(row, column) ...
                    + core(nonzero(left)) * core(nonzero(right)) ...
                    * sum(ambient_contribution) / noise_variance;
            end
        end
    end
    reactions{output_mode} = reaction;
end
end
