function [means, covariances, average_covariance] = ...
        rademacher_posterior_rows(field, precision)
%RADEMACHER_POSTERIOR_ROWS Exact posterior moments for a sign-vector prior.
%
% For each row b, this evaluates the distribution
%
%   q(a | b) proportional to exp(b*a' - 0.5*a*precision*a')
%
% on a in {-1,+1}^P.  The posterior covariance is also the Jacobian of
% the posterior mean with respect to the row field b.

field = double(field);
precision = double(precision);
channel_dimension = size(field, 2);
if ~isequal(size(precision), [channel_dimension, channel_dimension])
    error('The precision matrix has the wrong size.');
end
precision = (precision + precision.') / 2;

state_count = 2^channel_dimension;
bits = dec2bin(0:(state_count - 1), channel_dimension) - '0';
states = 2 * double(bits) - 1;
quadratic = 0.5 * sum((states * precision) .* states, 2);

row_count = size(field, 1);
means = zeros(row_count, channel_dimension);
covariances = zeros(channel_dimension, channel_dimension, row_count);
for row = 1:row_count
    log_weights = states * field(row, :).' - quadratic;
    log_weights = log_weights - max(log_weights);
    weights = exp(log_weights);
    weights = weights / sum(weights);
    mean_row = weights.' * states;
    second_moment = states.' * (states .* weights);
    covariance = second_moment - mean_row.' * mean_row;
    means(row, :) = mean_row;
    covariances(:, :, row) = (covariance + covariance.') / 2;
end
average_covariance = mean(covariances, 3);
end
