function outputs = run_representation_dynamics(config_path)
%RUN_REPRESENTATION_DYNAMICS Report CCA/probe calibration under exact AMP.
if nargin < 1, config_path = fullfile('configs', 'representation.json'); end
[config, source_config_path] = iclrexp.load_config(config_path);
experiment = config.representation;
required = {'dimension_sets','nu','gamma','horizon','se_samples','se_seed', ...
    'seeds','initialization','denoiser','probe_vector','probe_noise_variance','rank_tolerance'};
for index = 1:numel(required)
    assert(isfield(experiment, required{index}), ...
        'Missing representation setting: %s', required{index});
end
dimensions_by_size = double(experiment.dimension_sets);
assert(size(dimensions_by_size, 2) == 3 && all(dimensions_by_size(:) > 0), ...
    'Expected positive three-mode dimensions.');
assert(numel(experiment.probe_vector) == 2, 'The probe must have two entries.');
root = iclrexp.repository_root();
raw_dir = fullfile(root, 'results', 'raw');
table_dir = fullfile(root, 'results', 'tables');
if ~isfolder(raw_dir), mkdir(raw_dir); end
if ~isfolder(table_dir), mkdir(table_dir); end
tag = char(config.name);
copyfile(source_config_path, fullfile(raw_dir, ['config_', tag, '.json']));
T = double(experiment.horizon);
seeds = double(experiment.seeds(:));
core = iclrexp.make_core('mixed', [2, 2, 2], double(experiment.gamma));
probe = double(experiment.probe_vector(:));
noise = double(experiment.probe_noise_variance);
tolerance = double(experiment.rank_tolerance);
rows = repmat(layer_template(), size(dimensions_by_size,1)*numel(seeds)*3*(T+2), 1);
cursor = 0;
raw.core = core;
raw.by_size = cell(size(dimensions_by_size, 1), 1);
for size_index = 1:size(dimensions_by_size, 1)
    dimensions = dimensions_by_size(size_index, :);
    se = iclrexp.run_se(dimensions, core, experiment.nu, experiment.initialization, ...
        experiment.denoiser, T, experiment.se_samples, experiment.se_seed, false);
    se_states = states(se.A, se.X, probe, noise, tolerance, T);
    raw.by_size{size_index}.se_states = se_states;
    raw.by_size{size_index}.amp_states = cell(numel(seeds), 1);
    for seed_index = 1:numel(seeds)
        seed = seeds(seed_index);
        instance = iclrexp.make_instance(dimensions, core, experiment.nu, experiment.initialization, seed);
        amp = iclrexp.run_amp(instance, experiment.denoiser, T, 'mixed');
        empirical = states(instance.planted, amp.X, probe, noise, tolerance, T);
        raw.by_size{size_index}.amp_states{seed_index} = empirical;
        for time = 0:T+1
            for mode = 1:3
                e = empirical{mode,time+1}; s = se_states{mode,time+1};
                row = layer_template();
                row.size_index=size_index; row.i1=dimensions(1); row.i2=dimensions(2); row.i3=dimensions(3);
                row.geometric_size=prod(dimensions)^(1/3); row.variant="mixed";
                row.seed=seed; row.time=time; row.mode=mode;
                row.empirical_cca_valid=e.cca_valid; row.se_cca_valid=s.cca_valid;
                row.cca_comparison_valid=e.cca_valid && s.cca_valid;
                row.empirical_top_cca=e.top_canonical_correlation; row.se_top_cca=s.top_canonical_correlation;
                row.top_cca_absolute_error=absolute_error(row.empirical_top_cca,row.se_top_cca);
                row.empirical_probe_valid=e.probe_valid; row.se_probe_valid=s.probe_valid;
                row.probe_comparison_valid=e.probe_valid && s.probe_valid;
                row.empirical_probe_risk=e.probe_risk; row.se_probe_risk=s.probe_risk;
                row.probe_risk_relative_error=absolute_error(e.probe_risk,s.probe_risk)/max(abs(s.probe_risk),eps);
                cursor=cursor+1; rows(cursor)=row;
            end
        end
        fprintf('CCA/probe size [%d %d %d], seed %d complete\n', dimensions, seed);
        clear instance amp empirical;
    end
    clear se;
end
layers = struct2table(rows);
summary_rows = repmat(summary_template(), size(dimensions_by_size,1), 1);
for size_index = 1:size(dimensions_by_size,1)
    selected=layers.size_index==size_index; first=find(selected,1);
    row=summary_template(); row.size_index=size_index;
    row.i1=layers.i1(first); row.i2=layers.i2(first); row.i3=layers.i3(first);
    row.geometric_size=layers.geometric_size(first); row.variant="mixed";
    row.seed_count=numel(unique(layers.seed(selected)));
    [row.top_cca_absolute_error_mean,row.top_cca_absolute_error_standard_error]= ...
        seedwise_mean(layers,selected,'top_cca_absolute_error');
    [row.probe_risk_relative_error_mean,row.probe_risk_relative_error_standard_error]= ...
        seedwise_mean(layers,selected,'probe_risk_relative_error');
    [row.cca_valid_fraction_mean,row.cca_valid_fraction_standard_error]= ...
        seedwise_mean(layers,selected,'cca_comparison_valid');
    [row.probe_valid_fraction_mean,row.probe_valid_fraction_standard_error]= ...
        seedwise_mean(layers,selected,'probe_comparison_valid');
    summary_rows(size_index)=row;
end
summary=struct2table(summary_rows);
writetable(layers,fullfile(table_dir,['representation_layers_',tag,'.csv']));
writetable(summary,fullfile(table_dir,['representation_summary_',tag,'.csv']));
outputs=struct('config',config,'layers',layers,'summary',summary);
save(fullfile(raw_dir,['representation_',tag,'.mat']),'outputs','raw','-v7.3');
disp(summary);
end

function result=states(planted,representations,probe,noise,tolerance,T)
result=cell(3,T+2);
for mode=1:3
    for time=0:T+1
        result{mode,time+1}=iclrexp.representation_metrics(planted{mode}, ...
            representations{mode,time+1},probe,noise,tolerance);
    end
end
end

function value=absolute_error(first,second)
if isfinite(first) && isfinite(second), value=abs(first-second); else, value=NaN; end
end

function [value_mean,standard_error]=seedwise_mean(table_value,selected,field_name)
seeds=unique(table_value.seed(selected)); seed_values=nan(numel(seeds),1);
for index=1:numel(seeds)
    values=table_value.(field_name)(selected & table_value.seed==seeds(index));
    values=values(isfinite(values));
    if ~isempty(values), seed_values(index)=mean(values); end
end
seed_values=seed_values(isfinite(seed_values));
if isempty(seed_values), value_mean=NaN; standard_error=NaN; return; end
value_mean=mean(seed_values);
if isscalar(seed_values), standard_error=0; else, standard_error=std(seed_values)/sqrt(numel(seed_values)); end
end

function row=layer_template()
row=struct('size_index',0,'i1',0,'i2',0,'i3',0,'geometric_size',0,'variant',"mixed", ...
    'seed',0,'time',0,'mode',0,'empirical_cca_valid',false,'se_cca_valid',false, ...
    'cca_comparison_valid',false,'empirical_top_cca',NaN,'se_top_cca',NaN, ...
    'top_cca_absolute_error',NaN,'empirical_probe_valid',false,'se_probe_valid',false, ...
    'probe_comparison_valid',false,'empirical_probe_risk',NaN,'se_probe_risk',NaN, ...
    'probe_risk_relative_error',NaN);
end

function row=summary_template()
row=struct('size_index',0,'i1',0,'i2',0,'i3',0,'geometric_size',0,'variant',"mixed", ...
    'seed_count',0,'top_cca_absolute_error_mean',NaN,'top_cca_absolute_error_standard_error',NaN, ...
    'probe_risk_relative_error_mean',NaN,'probe_risk_relative_error_standard_error',NaN, ...
    'cca_valid_fraction_mean',NaN,'cca_valid_fraction_standard_error',NaN, ...
    'probe_valid_fraction_mean',NaN,'probe_valid_fraction_standard_error',NaN);
end
