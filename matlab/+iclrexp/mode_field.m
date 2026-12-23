function field = mode_field(tensor, factors, core, output_mode, scale)
%MODE_FIELD Contract a tensor against the general-core factor feature.

N = numel(factors);
other_modes = find((1:N) ~= output_mode);
permutation = [output_mode, other_modes];
mode_matrix = reshape(permute(tensor, permutation), ...
    size(tensor, output_mode), []);
field = mode_matrix * iclrexp.mode_feature(factors, core, output_mode) / scale;
end
