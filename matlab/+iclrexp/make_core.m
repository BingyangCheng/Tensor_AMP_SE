function core = make_core(kind, dimensions, gamma)
%MAKE_CORE Construct the fixed cores used by the experiments.

dimensions = double(dimensions(:).');
switch lower(kind)
    case 'mixed'
        N = numel(dimensions);
        if N < 3 || any(dimensions ~= 2)
            error(['The mixed-core family requires N >= 3 and two ', ...
                'channels in every mode.']);
        end
        core = zeros(dimensions);
        all_one = repmat({1}, 1, N);
        all_two = repmat({2}, 1, N);
        core(all_one{:}) = 1;
        core(all_two{:}) = 1;
        for mode = 1:N
            mixed_index = all_two;
            mixed_index{mode} = 1;
            core(mixed_index{:}) = gamma;
        end

    case 'diagonal'
        if any(dimensions ~= dimensions(1))
            error('A diagonal core requires equal channel dimensions.');
        end
        core = zeros(dimensions);
        for r = 1:dimensions(1)
            index = repmat({r}, 1, numel(dimensions));
            core(index{:}) = 1;
        end

    otherwise
        error('Unknown core kind: %s', kind);
end
end
