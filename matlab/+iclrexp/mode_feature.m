function feature = mode_feature(factors, core, output_mode)
%MODE_FEATURE Build all core-contracted features for one tensor mode.

N = numel(factors);
if N < 2
    error('At least two factor matrices are required.');
end

core_dimensions = size(core);
if numel(core_dimensions) > N && any(core_dimensions((N + 1):end) ~= 1)
    error('The core order exceeds the number of factor matrices.');
end
core_dimensions(end + 1:N) = 1;
core_dimensions = core_dimensions(1:N);
row_dimensions = cellfun(@(x) size(x, 1), factors);
for mode = 1:N
    if size(factors{mode}, 2) ~= core_dimensions(mode)
        error('Factor %d has the wrong channel dimension.', mode);
    end
end
other_modes = find((1:N) ~= output_mode);
feature = zeros(prod(row_dimensions(other_modes)), core_dimensions(output_mode));

nonzero = find(core ~= 0);
for ell = 1:numel(nonzero)
    index = cell(1, N);
    [index{:}] = ind2sub(core_dimensions, nonzero(ell));
    channels = cellfun(@double, index);

    product_vector = factors{other_modes(1)}(:, channels(other_modes(1)));
    for position = 2:numel(other_modes)
        mode = other_modes(position);
        product_vector = kron( ...
            factors{mode}(:, channels(mode)), product_vector);
    end
    feature(:, channels(output_mode)) = ...
        feature(:, channels(output_mode)) + core(nonzero(ell)) * product_vector;
end
end
