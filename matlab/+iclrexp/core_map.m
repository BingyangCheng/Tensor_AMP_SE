function value = core_map(core, matrices, output_mode, alpha)
%CORE_MAP Evaluate the finite signal/covariance map induced by a fixed core.

N = numel(matrices);
core_dimensions = size(core);
core_dimensions(end + 1:N) = 1;
nonzero = find(core ~= 0);
subscripts = zeros(numel(nonzero), N);
for ell = 1:numel(nonzero)
    index = cell(1, N);
    [index{:}] = ind2sub(core_dimensions, nonzero(ell));
    subscripts(ell, :) = cellfun(@double, index);
end

value = zeros(core_dimensions(output_mode));
for left = 1:numel(nonzero)
    for right = 1:numel(nonzero)
        coefficient = alpha * core(nonzero(left)) * core(nonzero(right));
        for mode = 1:N
            if mode ~= output_mode
                coefficient = coefficient * matrices{mode}( ...
                    subscripts(left, mode), subscripts(right, mode));
            end
        end
        row = subscripts(left, output_mode);
        column = subscripts(right, output_mode);
        value(row, column) = value(row, column) + coefficient;
    end
end
end
