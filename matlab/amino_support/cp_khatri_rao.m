function product = cp_khatri_rao(factors)
%CP_KHATRI_RAO Columnwise Kronecker product in reverse mode order.
% Independent array implementation for the complete-tensor CP-AMP runner.
% The first factor's row index varies fastest (MATLAB unfolding order).
assert(iscell(factors) && ~isempty(factors), 'Expected a nonempty cell array.');
rank = size(factors{1}, 2);
product = factors{1};
for mode = 2:numel(factors)
    next = factors{mode};
    assert(ismatrix(next) && size(next, 2) == rank, 'Column counts must agree.');
    product = reshape(reshape(product, [], 1, rank) .* ...
        reshape(next, 1, [], rank), [], rank);
end
end
