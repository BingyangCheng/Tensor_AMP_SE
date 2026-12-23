function selected = iteration_config(config, iteration)
%ITERATION_CONFIG Select a frozen time schedule or retain legacy settings.
% A scalar struct with by_time stores one shared or mode-cell setting per
% iteration, indexed from t=0. All other configurations pass through unchanged.
if isstruct(config) && isscalar(config) && isfield(config, 'by_time')
    validateattributes(iteration, {'numeric'}, ...
        {'scalar', 'integer', 'nonnegative'});
    assert(iscell(config.by_time) && iteration < numel(config.by_time), ...
        'The frozen denoiser schedule does not cover this iteration.');
    selected = config.by_time{iteration + 1};
else
    selected = config;
end
end
