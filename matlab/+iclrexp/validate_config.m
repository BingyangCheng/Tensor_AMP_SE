function validate_config(config)
%VALIDATE_CONFIG Check the required experiment blocks before a long run.

required_blocks = {'augmented_closure', 'reaction', 'finite_size'};
for index = 1:numel(required_blocks)
    if ~isfield(config, required_blocks{index})
        error('Missing configuration block: %s', required_blocks{index});
    end
end

require_fields(config.augmented_closure, ...
    {'dimensions', 'nu', 'gamma', 'horizon', 'se_samples', 'seeds', ...
    'initialization', 'denoiser'}, 'augmented_closure');
require_fields(config.reaction, ...
    {'nu', 'gamma', 'horizon', 'se_samples', 'seeds', ...
    'variants', 'initialization', 'denoiser'}, 'reaction');
require_fields(config.finite_size, ...
    {'dimension_sets', 'nu', 'horizon', 'se_samples', 'seeds', ...
    'initialization', 'denoiser'}, 'finite_size');

assert_mode_shape(config.augmented_closure.dimensions, ...
    'augmented_closure.dimensions');
if isfield(config.reaction, 'dimension_sets')
    assert_dimension_sets(config.reaction.dimension_sets, ...
        'reaction.dimension_sets');
elseif isfield(config.reaction, 'dimensions')
    assert_mode_shape(config.reaction.dimensions, 'reaction.dimensions');
else
    error(['Missing configuration field: reaction.dimension_sets ', ...
        'or reaction.dimensions']);
end
assert_dimension_sets(config.finite_size.dimension_sets, ...
    'finite_size.dimension_sets');
if ~isfield(config.finite_size, 'gammas') ...
        && ~isfield(config.finite_size, 'gamma')
    error('Missing configuration field: finite_size.gammas or gamma');
end
if isfield(config.reaction, 'ablation_size_index')
    size_count = 1;
    if isfield(config.reaction, 'dimension_sets')
        size_count = size(config.reaction.dimension_sets, 1);
    end
    index = double(config.reaction.ablation_size_index);
    if index < 1 || index > size_count || index ~= floor(index)
        error('reaction.ablation_size_index is outside dimension_sets.');
    end
end
end

function require_fields(block, fields, block_name)
for index = 1:numel(fields)
    if ~isfield(block, fields{index})
        error('Missing configuration field: %s.%s', ...
            block_name, fields{index});
    end
end
end

function assert_mode_shape(value, field_name)
if numel(value) ~= 3
    error('%s must contain exactly three mode sizes.', field_name);
end
end

function assert_dimension_sets(value, field_name)
if size(value, 2) ~= 3
    error('%s must have one three-mode size vector per row.', field_name);
end
end
