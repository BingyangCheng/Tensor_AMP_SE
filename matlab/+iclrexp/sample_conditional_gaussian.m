function current = sample_conditional_gaussian(history, covariance_blocks, time, sample_count, dimension)
%SAMPLE_CONDITIONAL_GAUSSIAN Extend a possibly singular Gaussian history.

current_covariance = covariance_blocks{time + 1, time + 1};
if time == 0
    conditional_mean = zeros(sample_count, dimension);
    conditional_covariance = current_covariance;
else
    past_dimension = time * dimension;
    past_covariance = zeros(past_dimension);
    past_current_covariance = zeros(past_dimension, dimension);
    stacked_history = zeros(sample_count, past_dimension);

    for left_time = 0:(time - 1)
        left_columns = left_time * dimension + (1:dimension);
        stacked_history(:, left_columns) = history{left_time + 1};
        past_current_covariance(left_columns, :) = ...
            covariance_blocks{left_time + 1, time + 1};
        for right_time = 0:(time - 1)
            right_columns = right_time * dimension + (1:dimension);
            past_covariance(left_columns, right_columns) = ...
                covariance_blocks{left_time + 1, right_time + 1};
        end
    end

    past_covariance = (past_covariance + past_covariance.') / 2;
    regression = pinv(past_covariance, 1e-10) * past_current_covariance;
    conditional_mean = stacked_history * regression;
    conditional_covariance = current_covariance ...
        - past_current_covariance.' * regression;
end

conditional_covariance = (conditional_covariance + conditional_covariance.') / 2;
[vectors, values] = eig(conditional_covariance, 'vector');
values = max(real(values), 0);
square_root = vectors * diag(sqrt(values)) * vectors.';
current = conditional_mean + randn(sample_count, dimension) * square_root;
end
