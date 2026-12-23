function instance = make_instance(dimensions, core, nu, initialization, seed)
%MAKE_INSTANCE Generate one fully observed Gaussian multilinear instance.

rng(double(seed), 'twister');
dimensions = double(dimensions(:).');
N = numel(dimensions);
core_dimensions = size(core);
core_dimensions(end + 1:N) = 1;

planted = cell(N, 1);
initial = cell(N, 1);
for mode = 1:N
    planted{mode} = randn(dimensions(mode), core_dimensions(mode));
    initial{mode} = iclrexp.sample_initial_rows(planted{mode}, ...
        iclrexp.mode_config(initialization, mode));
end

geometric_size = prod(dimensions)^(1 / N);
noise_variance = double(nu) * geometric_size^(N - 1);
signal = iclrexp.tensor_from_factors(planted, core);
noise = randn(dimensions);

instance.dimensions = dimensions;
instance.geometric_size = geometric_size;
instance.nu = double(nu);
instance.noise_variance = noise_variance;
instance.core = core;
instance.planted = planted;
instance.initial = initial;
instance.signal = signal;
instance.noise = noise;
instance.observation = signal + sqrt(noise_variance) * noise;
instance.seed = double(seed);
end
