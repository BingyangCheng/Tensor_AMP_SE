function covariances = factorized_covariances( ...
        factors, core, noise_variance)
%FACTORIZED_COVARIANCES Form covariance inputs from mode-wise overlaps.
%
% The result is exactly the same as DIRECT_FEATURE_COVARIANCES.  This
% implementation first computes the fixed-dimensional iterate overlaps and
% evaluates the core-induced covariance map.

N = numel(factors);
dimensions = cellfun(@(factor) size(factor, 1), factors);
overlaps = cell(N, 1);
for mode = 1:N
    overlaps{mode} = factors{mode}.' * factors{mode} / dimensions(mode);
end

covariances = cell(N, 1);
for output_mode = 1:N
    alpha = prod(dimensions((1:N) ~= output_mode)) / noise_variance;
    covariances{output_mode} = iclrexp.core_map( ...
        core, overlaps, output_mode, alpha);
end
end
