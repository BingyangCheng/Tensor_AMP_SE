function outputs = run_frozen_map_deployment(export_path)
%RUN_FROZEN_MAP_DEPLOYMENT Evaluate the reported frozen-map factor MSE.
root=iclrexp.repository_root();
if nargin<1
    export_path=fullfile('python','exports','frozen_map_deployment_surrogate_ranking.json');
end
export_path=resolve_path(root,export_path);
payload=jsondecode(fileread(export_path)); validate_payload(payload);
tag=export_tag(export_path);
model=payload.model; deployment=payload.deployment; maps=payload.maps;
count=object_count(maps); T=double(model.horizon);
sizes=double(deployment.test_mode_sizes);
if isvector(sizes), sizes=reshape(sizes,1,[]); end
seeds=double(deployment.test_seeds(:)); se_seeds=double(deployment.se_reference_seeds(:));
core=iclrexp.make_core('mixed',[2,2,2],double(model.gamma));
initialization=struct('type','mismatched','mix',double(model.initialization_mix), ...
    'noise_scale',double(model.initialization_noise_scale));
raw_dir=fullfile(root,'results','raw'); table_dir=fullfile(root,'results','tables');
if ~isfolder(raw_dir), mkdir(raw_dir); end
if ~isfolder(table_dir), mkdir(table_dir); end

reference_rows=repmat(reference_template(),count*numel(se_seeds),1);
reference_means=zeros(count,1); cursor=0;
for map_index=1:count
    map=object_at(maps,map_index); losses=zeros(numel(se_seeds),1);
    for k=1:numel(se_seeds)
        timer=tic;
        se=iclrexp.run_se(sizes(1,:),core,model.nu,initialization,map.denoiser,T, ...
            deployment.se_reference_samples_per_mode,se_seeds(k),false);
        elapsed=toc(timer);
        losses(k)=normalized_latent_mse(se.X(:,T+2),se.A);
        assert(isfinite(losses(k)),'Non-finite SE loss.');
        row=reference_template(); row.map_index=map_index; row.map_name=string(map.name);
        row.source=string(map.source); row.se_seed=se_seeds(k);
        row.final_normalized_latent_mse=losses(k); row.runtime_seconds=elapsed;
        cursor=cursor+1; reference_rows(cursor)=row;
        clear se;
    end
    reference_means(map_index)=mean(losses);
    fprintf('SE reference map %d/%d complete\n',map_index,count);
end
reference=struct2table(reference_rows);
seed_rows=repmat(seed_template(),size(sizes,1)*numel(seeds)*count,1);
generation_rows=repmat(generation_template(),size(sizes,1)*numel(seeds),1);
cursor=0; generation_cursor=0;
for size_index=1:size(sizes,1)
    dimensions=sizes(size_index,:);
    for k=1:numel(seeds)
        timer=tic;
        instance=iclrexp.make_instance(dimensions,core,model.nu,initialization,seeds(k));
        generation_seconds=toc(timer);
        generation=generation_template(); generation.size_index=size_index;
        generation.i1=dimensions(1); generation.i2=dimensions(2); generation.i3=dimensions(3);
        generation.geometric_size=prod(dimensions)^(1/3); generation.test_seed=seeds(k);
        generation.generation_seconds=generation_seconds;
        generation_cursor=generation_cursor+1; generation_rows(generation_cursor)=generation;
        for map_index=1:count
            map=object_at(maps,map_index); timer=tic;
            amp=iclrexp.run_amp(instance,map.denoiser,T,'mixed'); elapsed=toc(timer);
            loss=normalized_latent_mse(amp.X(:,T+2),instance.planted);
            assert(isfinite(loss),'Non-finite finite-system loss.');
            row=seed_template(); row.map_index=map_index; row.map_name=string(map.name);
            row.source=string(map.source); row.size_index=size_index;
            row.i1=dimensions(1); row.i2=dimensions(2); row.i3=dimensions(3);
            row.geometric_size=prod(dimensions)^(1/3); row.test_seed=seeds(k);
            row.final_normalized_latent_mse=loss;
            row.se_final_normalized_latent_mse=reference_means(map_index);
            row.absolute_mse_calibration_error=abs(loss-reference_means(map_index));
            row.forward_seconds=elapsed; row.shared_instance_generation_seconds=generation_seconds;
            cursor=cursor+1; seed_rows(cursor)=row; clear amp;
        end
        clear instance;
        fprintf('Finite size %d/%d, seed %d/%d complete\n',size_index,size(sizes,1),k,numel(seeds));
    end
end
seed=struct2table(seed_rows); generation=struct2table(generation_rows);
summary_rows=repmat(summary_template(),size(sizes,1)*count,1); cursor=0;
for map_index=1:count
    for size_index=1:size(sizes,1)
        data=seed(seed.size_index==size_index & seed.map_index==map_index,:);
        row=summary_template(); row.map_index=map_index; row.map_name=data.map_name(1);
        row.source=data.source(1); row.size_index=size_index;
        row.i1=data.i1(1); row.i2=data.i2(1); row.i3=data.i3(1); row.geometric_size=data.geometric_size(1);
        row.test_seed_count=height(data); row.se_seed_count=numel(se_seeds);
        row.se_final_normalized_latent_mse=reference_means(map_index);
        [row.final_normalized_latent_mse_mean,row.final_normalized_latent_mse_standard_error]= ...
            mean_and_se(data.final_normalized_latent_mse);
        [row.absolute_mse_calibration_error_mean,row.absolute_mse_calibration_error_standard_error]= ...
            mean_and_se(data.absolute_mse_calibration_error);
        [row.forward_seconds_mean,row.forward_seconds_standard_error]=mean_and_se(data.forward_seconds);
        cursor=cursor+1; summary_rows(cursor)=row;
    end
end
summary=struct2table(summary_rows);
writetable(reference,fullfile(table_dir,['frozen_map_se_reference_',tag,'.csv']));
writetable(seed,fullfile(table_dir,['frozen_map_seed_',tag,'.csv']));
writetable(summary,fullfile(table_dir,['frozen_map_summary_',tag,'.csv']));
writetable(generation,fullfile(table_dir,['frozen_map_instance_generation_',tag,'.csv']));
[~,name,extension]=fileparts(export_path);
portable_export_path=fullfile('python','exports',[name,extension]);
outputs=struct('reference',reference,'seed',seed,'summary',summary,'instance_generation',generation);
save(fullfile(raw_dir,['frozen_map_deployment_',tag,'.mat']),'payload','portable_export_path','outputs','-v7.3');
end

function row=reference_template()
row=struct('map_index',0,'map_name',"",'source',"",'se_seed',0, ...
    'final_normalized_latent_mse',NaN,'runtime_seconds',0);
end
function row=seed_template()
row=struct('map_index',0,'map_name',"",'source',"",'size_index',0,'i1',0,'i2',0,'i3',0, ...
    'geometric_size',0,'test_seed',0,'final_normalized_latent_mse',NaN, ...
    'se_final_normalized_latent_mse',NaN,'absolute_mse_calibration_error',NaN, ...
    'forward_seconds',0,'shared_instance_generation_seconds',0);
end
function row=summary_template()
row=struct('map_index',0,'map_name',"",'source',"",'size_index',0,'i1',0,'i2',0,'i3',0, ...
    'geometric_size',0,'test_seed_count',0,'se_seed_count',0,'se_final_normalized_latent_mse',NaN, ...
    'final_normalized_latent_mse_mean',NaN,'final_normalized_latent_mse_standard_error',NaN, ...
    'absolute_mse_calibration_error_mean',NaN,'absolute_mse_calibration_error_standard_error',NaN, ...
    'forward_seconds_mean',0,'forward_seconds_standard_error',0);
end
function row=generation_template()
row=struct('size_index',0,'i1',0,'i2',0,'i3',0,'geometric_size',0, ...
    'test_seed',0,'generation_seconds',0);
end


function value = normalized_latent_mse(estimates, planted)
total = 0;
total_dimension = 0;
for mode = 1:numel(planted)
    difference = estimates{mode} - planted{mode};
    total = total + mean(sum(difference.^2, 2));
    total_dimension = total_dimension + size(planted{mode}, 2);
end
value = total / total_dimension;
end

function [value_mean, standard_error] = mean_and_se(values)
values = values(isfinite(values));
if isempty(values)
    value_mean = NaN;
    standard_error = NaN;
elseif isscalar(values)
    value_mean = values;
    standard_error = 0;
else
    value_mean = mean(values);
    standard_error = std(values) / sqrt(numel(values));
end
end

function count = object_count(values)
count = numel(values);
end

function value = object_at(values, index)
if iscell(values)
    value = values{index};
else
    value = values(index);
end
end

function path = resolve_path(root_dir, path)
path = char(path);
if ~isfile(path)
    path = fullfile(root_dir, path);
end
if ~isfile(path)
    error('Frozen-map deployment export not found: %s', path);
end
end

function tag = export_tag(path)
[~, stem] = fileparts(path);
prefix = 'frozen_map_deployment_';
if startsWith(stem, prefix)
    tag = extractAfter(stem, strlength(prefix));
else
    tag = stem;
end
tag = char(tag);
end

function validate_payload(payload)
required = {'model', 'deployment', 'maps', ...
    'same_weights_across_all_test_sizes', ...
    'seed_partition'};
for index = 1:numel(required)
    if ~isfield(payload, required{index})
        error('Missing Frozen-map export field: %s', required{index});
    end
end
if ~logical(payload.same_weights_across_all_test_sizes)
    error('Frozen-map export does not freeze one map across test sizes.');
end
if object_count(payload.maps) < 1
    error('Frozen-map export contains no maps.');
end

model_required = {'mode_sizes_for_se', 'nu', 'gamma', 'horizon', ...
    'initialization_mix', 'initialization_noise_scale'};
require_fields(payload.model, model_required, 'model');
deployment_required = {'test_mode_sizes', 'test_seeds', ...
    'se_reference_samples_per_mode', 'se_reference_seeds'};
require_fields(payload.deployment, deployment_required, 'deployment');

dimensions = double(payload.deployment.test_mode_sizes);
if isvector(dimensions), dimensions = reshape(dimensions, 1, []); end
reference_dimensions = double(payload.model.mode_sizes_for_se(:).');
if size(dimensions, 2) ~= numel(reference_dimensions) ...
        || any(~isfinite(dimensions(:))) || any(dimensions(:) <= 0) ...
        || any(abs(dimensions(:) - round(dimensions(:))) > 0)
    error('Frozen-map deployment dimensions must be positive integer rows.');
end
if isempty(reference_dimensions) ...
        || any(~isfinite(reference_dimensions)) ...
        || any(reference_dimensions <= 0) ...
        || any(abs(reference_dimensions - round(reference_dimensions)) > 0)
    error('Frozen-map SE reference dimensions must be positive integers.');
end
ratios = dimensions ./ reference_dimensions;
if any(max(ratios, [], 2) - min(ratios, [], 2) > 1e-12)
    error('Frozen-map deployment sizes do not preserve the reference aspect ratios.');
end

partitions = payload.seed_partition;
partition_fields = {'candidate_generation', 'validation', 'deployment_test', ...
    'deployment_se_reference', 'bootstrap'};
require_fields(partitions, partition_fields, 'seed partition');
if ~isequal(double(payload.deployment.test_seeds(:)), ...
        double(partitions.deployment_test(:)))
    error('Frozen-map deployment seeds disagree with the frozen seed partition.');
end
if ~isequal(double(payload.deployment.se_reference_seeds(:)), ...
        double(partitions.deployment_se_reference(:)))
    error('Frozen-map SE-reference seeds disagree with the frozen seed partition.');
end
all_seeds = [];
for index = 1:numel(partition_fields)
    partition_seeds = double(partitions.(partition_fields{index})(:));
    if isempty(partition_seeds) || any(~isfinite(partition_seeds)) ...
            || any(abs(partition_seeds - round(partition_seeds)) > 0)
        error('Frozen-map seed partition %s is not finite and integer-valued.', ...
            partition_fields{index});
    end
    all_seeds = [all_seeds; partition_seeds]; %#ok<AGROW>
end
if numel(unique(all_seeds)) ~= numel(all_seeds)
    error('Candidate generation, validation, deployment, and bootstrap seeds overlap.');
end

map_names = strings(object_count(payload.maps), 1);
for index = 1:object_count(payload.maps)
    map_entry = object_at(payload.maps, index);
    require_fields(map_entry, {'name', 'source', 'denoiser'}, 'map');
    require_fields(map_entry.denoiser, {'type', 'weight', 'amplitude'}, ...
        'map denoiser');
    map_names(index) = string(map_entry.name);
    weight = double(map_entry.denoiser.weight);
    amplitude = double(map_entry.denoiser.amplitude);
    if strlength(strtrim(map_names(index))) == 0
        error('Frozen-map export contains an empty map name.');
    end
    if ~strcmpi(string(map_entry.denoiser.type), "tanh") ...
            || ~isequal(size(weight), [2, 2]) ...
            || any(~isfinite(weight(:))) || any(abs(weight(:)) >= 3) ...
            || ~isscalar(amplitude) || ~isfinite(amplitude) ...
            || amplitude <= 0.05 || amplitude >= 3
        error('Frozen-map export contains an invalid coupled tanh map.');
    end
    source = string(map_entry.source);
    if source ~= "fixed_baseline"
        error('The reported panel contains only fixed, untrained maps.');
    end
end
if numel(unique(map_names)) ~= numel(map_names)
    error('Frozen-map export contains duplicate map names.');
end
end

function require_fields(value, fields, label)
for index = 1:numel(fields)
    if ~isfield(value, fields{index})
        error('Missing Frozen-map %s field: %s', label, fields{index});
    end
end
end
