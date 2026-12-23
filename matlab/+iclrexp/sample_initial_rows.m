function rows = sample_initial_rows(planted_rows, initialization)
%SAMPLE_INITIAL_ROWS Draw an initialization coupled to the planted rows.

dimension = size(planted_rows, 2);
switch lower(initialization.type)
    case 'matched'
        rho = double(initialization.rho);
        if rho < 0 || rho > 1
            error('Matched initialization requires rho in [0, 1].');
        end
        rows = rho * planted_rows ...
            + sqrt(max(rho * (1 - rho), 0)) * randn(size(planted_rows));

    case 'mismatched'
        mixing = double(initialization.mix);
        if ~isequal(size(mixing), [dimension, dimension])
            error('Initialization mixing matrix has the wrong dimensions.');
        end
        rows = planted_rows * mixing ...
            + double(initialization.noise_scale) * randn(size(planted_rows));

    case 'correlated_unit_variance'
        rho = double(initialization.rho);
        if ~isscalar(rho) || rho < 0 || rho > 1
            error(['Correlated unit-variance initialization requires ', ...
                'rho in [0, 1].']);
        end
        rows = rho * planted_rows ...
            + sqrt(max(1 - rho^2, 0)) * randn(size(planted_rows));

    otherwise
        error('Unknown initialization type: %s', initialization.type);
end
end
