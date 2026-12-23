function tensor = tensor_from_factors(factors, core)
%TENSOR_FROM_FACTORS Form a fixed-order general-core tensor explicitly.

N = numel(factors);
if N < 2
    error('At least two factor matrices are required.');
end

dimensions = cellfun(@(x) size(x, 1), factors);
dimensions = dimensions(:).';
tensor = zeros(dimensions);
core_dimensions = size(core);
if numel(core_dimensions) > N && any(core_dimensions((N + 1):end) ~= 1)
    error('The core order exceeds the number of factor matrices.');
end
core_dimensions(end + 1:N) = 1;
core_dimensions = core_dimensions(1:N);
for mode = 1:N
    if size(factors{mode}, 2) ~= core_dimensions(mode)
        error('Factor %d has the wrong channel dimension.', mode);
    end
end

nonzero_entries = find(core ~= 0);
for ell = 1:numel(nonzero_entries)
    index = cell(1, N);
    [index{:}] = ind2sub(core_dimensions, nonzero_entries(ell));
    term = core(nonzero_entries(ell));
    for mode = 1:N
        shape = ones(1, N);
        shape(mode) = dimensions(mode);
        term = term .* reshape( ...
            factors{mode}(:, index{mode}), shape);
    end
    tensor = tensor + term;
end
end
