function value = core_derivative(core, matrices, output_mode, input_mode, direction, alpha)
%CORE_DERIVATIVE Apply D_input K_output to a matrix direction.

N = numel(matrices);
if input_mode == output_mode
    error('The differentiated mode must differ from the output mode.');
end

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
            if mode == output_mode
                continue;
            elseif mode == input_mode
                coefficient = coefficient * direction( ...
                    subscripts(left, mode), subscripts(right, mode));
            else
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
