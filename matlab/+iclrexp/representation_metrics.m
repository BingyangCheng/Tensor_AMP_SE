function metrics = representation_metrics( ...
    planted_rows, representation_rows, probe_vector, ...
    probe_noise_variance, rank_tolerance)
%REPRESENTATION_METRICS Compute centered population-style row statistics.

if nargin < 5
    rank_tolerance = 1e-10;
end
if size(planted_rows, 1) ~= size(representation_rows, 1)
    error('Planted and representation rows must have the same row count.');
end
if isempty(planted_rows) || isempty(representation_rows)
    error('Representation metrics require nonempty row matrices.');
end
if ~all(isfinite(planted_rows), 'all') ...
        || ~all(isfinite(representation_rows), 'all')
    error('Representation metrics require finite row matrices.');
end

probe_vector = double(probe_vector(:));
if numel(probe_vector) ~= size(planted_rows, 2)
    error('The probe vector has the wrong latent dimension.');
end
probe_noise_variance = double(probe_noise_variance);
if ~isscalar(probe_noise_variance) || probe_noise_variance < 0
    error('Probe noise variance must be a nonnegative scalar.');
end
rank_tolerance = double(rank_tolerance);
if ~isscalar(rank_tolerance) || rank_tolerance <= 0
    error('Rank tolerance must be a positive scalar.');
end

sample_count = size(planted_rows, 1);
mean_a = mean(planted_rows, 1);
mean_x = mean(representation_rows, 1);
centered_a = planted_rows - mean_a;
centered_x = representation_rows - mean_x;
sigma_a = centered_a.' * centered_a / sample_count;
sigma_x = centered_x.' * centered_x / sample_count;
sigma_ax = centered_a.' * centered_x / sample_count;
sigma_a = (sigma_a + sigma_a.') / 2;
sigma_x = (sigma_x + sigma_x.') / 2;

[inverse_sqrt_a, ~, rank_a, eigenvalues_a, condition_a, threshold_a] = ...
    psd_operators(sigma_a, rank_tolerance);
[inverse_sqrt_x, pseudoinverse_x, rank_x, eigenvalues_x, condition_x, ...
    threshold_x] = ...
    psd_operators(sigma_x, rank_tolerance);

canonical_count = min(size(sigma_a, 1), size(sigma_x, 1));
cca_valid = rank_a == size(sigma_a, 1) ...
    && rank_x == size(sigma_x, 1);
if ~cca_valid
    canonical_correlations = nan(canonical_count, 1);
else
    whitened_cross = inverse_sqrt_a * sigma_ax * inverse_sqrt_x;
    canonical_correlations = svd(whitened_cross, 'econ');
    canonical_correlations = min(max(real(canonical_correlations), 0), 1);
end

representation_energy = max(real(trace(sigma_x)), 0);
centered_alignment_frobenius = norm(sigma_ax, 'fro');
effective_rank_denominator = norm(sigma_x, 'fro')^2;
effective_rank_valid = effective_rank_denominator > rank_tolerance^2;
if ~effective_rank_valid
    effective_rank = NaN;
else
    effective_rank = trace(sigma_x)^2 / effective_rank_denominator;
end

signal_variance = real(probe_vector.' * sigma_a * probe_vector);
signal_variance = max(signal_variance, 0);
probe_valid = rank_x == size(sigma_x, 1);
if probe_valid
    explained_variance_raw = real(probe_vector.' * sigma_ax ...
        * pseudoinverse_x * sigma_ax.' * probe_vector);
    explained_variance = min(max(explained_variance_raw, 0), ...
        signal_variance);
    probe_risk = probe_noise_variance + signal_variance ...
        - explained_variance;
    if signal_variance > rank_tolerance
        probe_explained_fraction = explained_variance / signal_variance;
    else
        probe_explained_fraction = NaN;
    end
else
    explained_variance_raw = NaN;
    explained_variance = NaN;
    probe_risk = NaN;
    probe_explained_fraction = NaN;
end

metrics.sample_count = sample_count;
metrics.mean_a = mean_a;
metrics.mean_x = mean_x;
metrics.sigma_a = sigma_a;
metrics.sigma_x = sigma_x;
metrics.sigma_ax = sigma_ax;
metrics.rank_a = rank_a;
metrics.rank_x = rank_x;
metrics.eigenvalues_a = eigenvalues_a;
metrics.eigenvalues_x = eigenvalues_x;
metrics.minimum_eigenvalue_a = min(eigenvalues_a);
metrics.minimum_eigenvalue_x = min(eigenvalues_x);
metrics.maximum_eigenvalue_a = max(eigenvalues_a);
metrics.maximum_eigenvalue_x = max(eigenvalues_x);
metrics.rank_threshold_a = threshold_a;
metrics.rank_threshold_x = threshold_x;
metrics.condition_a = condition_a;
metrics.condition_x = condition_x;
metrics.cca_valid = cca_valid;
metrics.canonical_correlations = canonical_correlations;
metrics.top_canonical_correlation = max(canonical_correlations);
metrics.mean_canonical_correlation = mean(canonical_correlations);
metrics.representation_energy = representation_energy;
metrics.centered_alignment_frobenius = centered_alignment_frobenius;
metrics.effective_rank_valid = effective_rank_valid;
metrics.effective_rank = effective_rank;
metrics.probe_vector = probe_vector;
metrics.probe_noise_variance = probe_noise_variance;
metrics.probe_signal_variance = signal_variance;
metrics.probe_valid = probe_valid;
metrics.probe_explained_variance_raw = explained_variance_raw;
metrics.probe_explained_variance = explained_variance;
metrics.probe_explained_fraction = probe_explained_fraction;
metrics.probe_risk = probe_risk;
end

function [inverse_sqrt, pseudoinverse, numerical_rank, ...
    eigenvalues, condition_number, threshold] = ...
    psd_operators(matrix, rank_tolerance)
[vectors, eigenvalues] = eig((matrix + matrix.') / 2, 'vector');
eigenvalues = real(eigenvalues);
[eigenvalues, order] = sort(eigenvalues, 'descend');
vectors = vectors(:, order);
scale = max(max(eigenvalues), eps);
threshold = rank_tolerance * scale;
active = eigenvalues > threshold;
numerical_rank = sum(active);

inverse_values = zeros(size(eigenvalues));
inverse_sqrt_values = zeros(size(eigenvalues));
inverse_values(active) = 1 ./ eigenvalues(active);
inverse_sqrt_values(active) = 1 ./ sqrt(eigenvalues(active));
pseudoinverse = vectors * diag(inverse_values) * vectors.';
inverse_sqrt = vectors * diag(inverse_sqrt_values) * vectors.';
pseudoinverse = (pseudoinverse + pseudoinverse.') / 2;
inverse_sqrt = (inverse_sqrt + inverse_sqrt.') / 2;

if numerical_rank < numel(eigenvalues)
    condition_number = Inf;
else
    positive_values = eigenvalues(active);
    condition_number = max(positive_values) / min(positive_values);
end
end
