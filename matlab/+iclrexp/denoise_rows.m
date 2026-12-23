function [rows, average_jacobian] = denoise_rows(field, covariance, denoiser)
%DENOISE_ROWS Apply one fixed row denoiser and return its average Jacobian.

dimension = size(field, 2);
switch lower(denoiser.type)
    case 'gaussian'
        lambda = double(denoiser.lambda);
        if isscalar(lambda)
            precision = lambda * eye(dimension);
        elseif isvector(lambda)
            precision = diag(lambda);
        else
            precision = lambda;
        end
        system = (covariance + covariance.') / 2 + precision;
        average_jacobian = system \ eye(dimension);
        rows = field * average_jacobian;

    case 'tanh'
        weight = double(denoiser.weight);
        amplitude = double(denoiser.amplitude);
        transformed = field * weight;
        base = tanh(transformed);
        rows = amplitude * base;
        mean_slope = mean(amplitude * (1 - base.^2), 1);
        average_jacobian = weight * diag(mean_slope);

    otherwise
        error('Unknown denoiser type: %s', denoiser.type);
end
end
