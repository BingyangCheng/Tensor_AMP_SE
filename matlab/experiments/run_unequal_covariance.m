function outputs = run_unequal_covariance(stage, config_path)
%RUN_UNEQUAL_COVARIANCE Fixed unequal-channel, covariance-aware SE experiment.
if nargin < 1, stage = 'formal'; end
assert(strcmp(string(stage), "formal"), 'Only the reported formal stage is provided.');
root = iclrexp.repository_root();
if nargin < 2
    config_path = fullfile(root, 'configs', 'unequal_gaussian_mmse.json');
elseif ~isfile(config_path)
    config_path = fullfile(root, config_path);
end
config = jsondecode(fileread(config_path));
assert(strcmp(config.denoiser_type, 'gaussian_mmse'), 'Only the reported Gaussian row map is provided.');
[core, initialization, denoisers] = parameters(config);
tag = [char(config.name), '_', char(stage)];
raw_dir = fullfile(root, 'results', 'raw', tag);
table_dir = fullfile(root, 'results', 'tables');
log_dir = fullfile(root, 'results', 'logs');
for folder = {raw_dir, table_dir, log_dir}
    if ~isfolder(folder{1}), mkdir(folder{1}); end
end
diary(fullfile(log_dir, [tag, '.log']));
cleanup = onCleanup(@() diary('off')); %#ok<NASGU>
frozen_path = fullfile(raw_dir, 'configuration.json');
if isfile(frozen_path)
    assert(isequaln(jsondecode(fileread(frozen_path)), config), ...
        'Existing run has a different configuration; choose a new run name.');
else
    copyfile(config_path, frozen_path);
end
save(fullfile(raw_dir, 'parameters.mat'), 'config', 'core', 'initialization', 'denoisers');
checks = operator_checks(core, initialization, denoisers);
writetable(checks, fullfile(table_dir, [tag, '_checks.csv']));
disp(checks);
assert(all(checks.passed), 'Operator checks failed; formal evaluation stopped.');

dimensions = double(config.dimension_sets);
if isvector(dimensions), dimensions=dimensions(:).'; end
seeds = double(config.finite_seeds(:).');
se_seeds = double(config.se_seeds(:).');
sample_count = double(config.se_samples);
T = double(config.horizon);
ratios = dimensions ./ prod(dimensions, 2).^(1/3);
assert(max(abs(ratios - ratios(1,:)), [], 'all') < 1e-12, ...
    'Reference sharing requires identical aspect ratios.');
exact = iclrexp.gaussian_mmse_history(dimensions(1,:), core, config.nu, ...
    config.initial_signal_weight, T);
assert(exact.matching_error < 1e-12 && exact.closed_form_error < 1e-12, ...
    'Exact Gaussian SE does not preserve Bayes matching.');
assert(exact.minimum_history_eigenvalue > -1e-10, 'Invalid exact covariance history.');
save(fullfile(raw_dir, 'exact_se.mat'), 'exact', '-v7.3');
references = cell(numel(se_seeds),1);
for k = 1:numel(se_seeds)
    filename = fullfile(raw_dir, sprintf('se_%d.mat', se_seeds(k)));
    if isfile(filename)
        loaded = load(filename, 'history'); history = loaded.history;
    else
        timer = tic;
        se = iclrexp.run_se(dimensions(1,:), core, config.nu, initialization, ...
            denoisers, T, sample_count, se_seeds(k), false);
        history = compact_history(se, [], core, config.nu, T);
        history.sample_count = sample_count;
        history.seed = se_seeds(k);
        history.seconds = toc(timer);
        save(filename, 'history', '-v7.3');
        fprintf('MC-SE seed %d complete: %.2f s\n', se_seeds(k), history.seconds);
        clear se
    end
    references{k} = history;
end
target = exact;
mc_exact_blocks = table();
mc_exact_metrics = table();
for k=1:numel(references)
    discrepancy = block_errors(references{k}, exact, 0, se_seeds(k), 0, T);
    mc_exact_blocks = [mc_exact_blocks; discrepancy]; %#ok<AGROW>
    mc_exact_metrics = [mc_exact_metrics; summarize_one(discrepancy)]; %#ok<AGROW>
end
writetable(mc_exact_blocks, fullfile(table_dir, [tag, '_mc_vs_exact_blocks.csv']));
writetable(mc_exact_metrics, fullfile(table_dir, [tag, '_mc_vs_exact_metrics.csv']));
recovery = recovery_rows(exact, 0, 0, T, core);
mc_rows = block_errors(references{1}, references{2}, 0, 0, 0, T);
mc_summary = summarize_one(mc_rows);
writetable(mc_rows, fullfile(table_dir, [tag, '_mc_blocks.csv']));
writetable(mc_summary, fullfile(table_dir, [tag, '_mc_reference_difference.csv']));
all_blocks = table(); all_seed_metrics = table(); sensitivity = table();
failures={};
for size_index = 1:size(dimensions,1)
    dims = dimensions(size_index,:);
    for seed = seeds
      try
        filename = fullfile(raw_dir, sprintf('size_%d_seed_%d.mat', size_index, seed));
        if isfile(filename)
            loaded = load(filename, 'history', 'sensitivity_rows');
            history = loaded.history; sensitivity_rows = loaded.sensitivity_rows;
        else
            timer = tic;
            instance = iclrexp.make_instance(dims, core, config.nu, initialization, seed);
            amp = iclrexp.run_amp(instance, denoisers, T, 'mixed');
            history = compact_history(amp, instance, core, config.nu, T);
            sensitivity_rows = covariance_sensitivity(amp, denoisers, size_index, seed, T);
            history.seed = seed; history.seconds = toc(timer);
            save(filename, 'history', 'sensitivity_rows', '-v7.3');
            clear amp instance
        end
        blocks = block_errors(history, target, size_index, seed, prod(dims)^(1/3), T);
        assert(all(isfinite(blocks.absolute_error)), 'Nonfinite trajectory.');
        all_blocks = [all_blocks; blocks]; %#ok<AGROW>
        all_seed_metrics = [all_seed_metrics; summarize_one(blocks)]; %#ok<AGROW>
        sensitivity = [sensitivity; sensitivity_rows]; %#ok<AGROW>
        recovery = [recovery; recovery_rows(history, size_index, seed, T, core)]; %#ok<AGROW>
        fprintf('size=[%d %d %d] seed=%d complete: %.2f s\n', dims, seed, history.seconds);
        % Checkpoint each completion so partial runs are inspectable/resumable.
        writetable(all_seed_metrics, fullfile(table_dir, [tag, '_seed_metrics.csv']));
      catch problem
        if ~isfield(config,'continue_on_failure') || ~config.continue_on_failure
            rethrow(problem);
        end
        failures{end+1,1}=struct('size_index',size_index,'seed',seed, ...
            'error',string(getReport(problem,'extended','hyperlinks','off'))); %#ok<AGROW>
        clear amp instance
        writetable(struct2table(vertcat(failures{:})),fullfile(table_dir,[tag,'_failures.csv']));
        fprintf('FAILED trajectory retained: size %d seed %d: %s\n',size_index,seed,problem.message);
      end
    end
end
summary=table();
if ~isempty(all_seed_metrics)
    summary = aggregate_sizes(all_seed_metrics);
    writetable(all_blocks, fullfile(table_dir, [tag, '_blocks.csv']));
    writetable(summary, fullfile(table_dir, [tag, '_summary.csv']));
    writetable(sensitivity, fullfile(table_dir, [tag, '_covariance_sensitivity.csv']));
end
writetable(recovery, fullfile(table_dir, [tag, '_recovery.csv']));
outputs = struct('config', config, 'checks', checks, 'summary', summary, ...
    'mc_reference_difference', mc_summary, 'raw_directory', raw_dir);
outputs.failed_runs=failures;
outputs.all_trajectories_succeeded=isempty(failures);
save(fullfile(raw_dir, 'completed.mat'), 'outputs');
fprintf('\n%s finished. Results are not filtered by calibration quality.\n', tag);
disp(summary);
end

function [core, initialization, denoisers] = parameters(c)
P = double(c.channel_dimensions(:).');
k = 1:prod(P);
core = reshape(sin(k) + 0.35*cos(2*k), P);
core = core * sqrt(c.core_squared_norm / sum(core.^2, 'all'));
initialization = repmat({struct('type', 'matched', 'rho', c.initial_signal_weight)}, 3, 1);
denoisers = repmat({struct('type', 'gaussian', 'lambda', 1)}, 3, 1);
end

function checks = operator_checks(core, initialization, denoisers)
rng(22000, 'twister');
names = strings(0,1); values = []; tolerances = [];
P = size(core); factors = cell(3,1); Q = cell(3,1); dims = [4,5,6];
for n=1:3
    factors{n} = randn(dims(n), P(n)); Q{n} = factors{n}.'*factors{n}/dims(n);
end
epsilon = 1e-6;
for n=1:3
    field = randn(11,P(n)); S = Q{n}; H = randn(P(n)); H=(H+H.')/2;
    [rows, J] = iclrexp.denoise_rows(field,S,denoisers{n});
    numeric = zeros(P(n));
    for a=1:P(n)
        step = zeros(size(field)); step(:,a)=epsilon;
        plus = iclrexp.denoise_rows(field+step,S,denoisers{n});
        minus = iclrexp.denoise_rows(field-step,S,denoisers{n});
        numeric(a,:) = mean((plus-minus)/(2*epsilon),1);
    end
    add(sprintf('field_jacobian_mode_%d',n), norm(J-numeric,'fro'), 1e-8);
    plus = iclrexp.denoise_rows(field,S+epsilon*H,denoisers{n});
    minus = iclrexp.denoise_rows(field,S-epsilon*H,denoisers{n});
    predicted = -rows*H*J;
    add(sprintf('posterior_moment_identity_mode_%d',n), ...
        norm(J*(S*S+S)*J-(eye(P(n))-J),'fro'),1e-12);
    add(sprintf('covariance_derivative_mode_%d',n), ...
        norm((plus-minus)/(2*epsilon)-predicted,'fro'),1e-8);
    base = iclrexp.denoise_rows(field,zeros(P(n)),denoisers{n});
    assert(norm(rows-base,'fro')>1e-5, 'Covariance dependence is numerically absent.');
    feature = iclrexp.mode_feature(factors,core,n);
    alpha = prod(dims((1:3)~=n));
    value = iclrexp.core_map(core,Q,n,alpha);
    add(sprintf('feature_gram_mode_%d',n), norm(value-feature.'*feature,'fro')/norm(value,'fro'),1e-12);
    for m=setdiff(1:3,n)
        direction=randn(P(m)); qp=Q; qm=Q;
        qp{m}=qp{m}+epsilon*direction; qm{m}=qm{m}-epsilon*direction;
        numeric=(iclrexp.core_map(core,qp,n,alpha)-iclrexp.core_map(core,qm,n,alpha))/(2*epsilon);
        analytic=iclrexp.core_derivative(core,Q,n,m,direction,alpha);
        add(sprintf('core_derivative_%d_%d',n,m),norm(analytic-numeric,'fro')/max(1,norm(analytic,'fro')),1e-8);
    end
end
% Shared settings must retain identical random draws and recursion outputs.
est=cell(3,1); overlaps=cell(3,1); self=cell(3,1);
for n=1:3
    est{n}=.7*factors{n}+.2*randn(size(factors{n}));
    overlaps{n}=factors{n}.'*est{n}/dims(n);
    self{n}=est{n}.'*est{n}/dims(n);
end
truth=iclrexp.tensor_from_factors(factors,core);
reconstruction=iclrexp.tensor_from_factors(est,core);
direct=sum((truth-reconstruction).^2,'all')/prod(dims);
factored=tensor_contraction_power(core,Q)+tensor_contraction_power(core,self) ...
    -2*tensor_contraction_power(core,overlaps);
add('reconstruction_mse_factorization',abs(direct-factored)/max(1,direct),1e-12);
shared_init=initialization{1}; shared_map=denoisers{1}; shared_core=ones(2,2,2)/2;
i1=iclrexp.make_instance([5,6,7],shared_core,.6,shared_init,22005);
i2=iclrexp.make_instance([5,6,7],shared_core,.6,repmat({shared_init},3,1),22005);
a1=iclrexp.run_amp(i1,shared_map,1,'mixed');
a2=iclrexp.run_amp(i2,repmat({shared_map},3,1),1,'mixed');
add('shared_amp_compatibility', norm(vertcat(a1.X{:})-vertcat(a2.X{:}),'fro'),0);
s1=iclrexp.run_se([5,6,7],shared_core,.6,shared_init,shared_map,1,50,22006,false);
s2=iclrexp.run_se([5,6,7],shared_core,.6,repmat({shared_init},3,1),repmat({shared_map},3,1),1,50,22006,false);
add('shared_se_compatibility',norm(vertcat(s1.X{:})-vertcat(s2.X{:}),'fro'),0);
checks=table(names,values,tolerances,values<=tolerances, ...
    'VariableNames',{'check','error','tolerance','passed'});
    function add(name,value,tolerance)
        names(end+1,1)=string(name); values(end+1,1)=value; tolerances(end+1,1)=tolerance;
    end
end

function h = compact_history(r, instance, core, nu, T)
fields={'M','Q','K','J','Omega','Theta','MuA','MuX'};
for k=1:numel(fields), h.(fields{k})=r.(fields{k}); end
h.Bmean=cell(3,T+1); h.Ucov=cell(3,T+1,T+1);
h.Saa=cell(3,1);
for n=1:3, h.Saa{n}=r.SigmaA{n}+r.MuA{n}.'*r.MuA{n}; end
if isempty(instance)
    h.K=r.K;
    for n=1:3
        for t=0:T
            h.Bmean{n,t+1}=mean(r.B{n,t+1},1);
            for s=0:t
                h.Ucov{n,s+1,t+1}=r.K{n,s+1,t+1};
            end
        end
    end
else
    dims=instance.dimensions; I=prod(dims)^(1/3);
    for n=1:3
        alpha=prod(dims((1:3)~=n))/(nu*I^2);
        for t=0:T
            h.Bmean{n,t+1}=mean(r.B{n,t+1},1);
            for s=0:t
                args=cell(3,1);
                for m=1:3, args{m}=r.Q{m,s+1,t+1}; end
                h.K{n,s+1,t+1}=iclrexp.core_map(core,args,n,alpha);
                h.Ucov{n,s+1,t+1}=r.residual{n,s+1}.'*r.residual{n,t+1}/dims(n);
            end
        end
    end
end
end

function rows = block_errors(emp, ref, size_index, seed, I, T)
records={};
for n=1:3
    for t=0:T+1
        add('M',n,t,t,emp.M{n,t+1},ref.M{n,t+1});
        for s=0:t, add('Q',n,s,t,emp.Q{n,s+1,t+1},ref.Q{n,s+1,t+1}); end
        if t>=1, add('J',n,t,t,emp.J{n,t+1},ref.J{n,t+1}); end
        if t<=T
            add('Bmean',n,t,t,emp.Bmean{n,t+1},ref.Bmean{n,t+1});
            if t>=1, add('Omega',n,t,t,emp.Omega{n,t+1},ref.Omega{n,t+1}); end
            for s=0:t
                add('K',n,s,t,emp.K{n,s+1,t+1},ref.K{n,s+1,t+1});
                add('Ucov',n,s,t,emp.Ucov{n,s+1,t+1},ref.Ucov{n,s+1,t+1});
            end
        end
    end
end
rows=struct2table(vertcat(records{:}));
    function add(name,n,s,t,A,B)
        assert(isequal(size(A),size(B)) && ~isempty(A),'Block shape mismatch.');
        rec=struct('size_index',size_index,'seed',seed,'geometric_size',I, ...
            'statistic',string(name),'mode',n,'time_s',s,'time_t',t, ...
            'entries',numel(A),'absolute_error',norm(A-B,'fro'),'reference_norm',norm(B,'fro'));
        records{end+1,1}=rec;
    end
end

function output = summarize_one(blocks)
names=unique(blocks.statistic,'stable'); records=cell(numel(names),1);
for k=1:numel(names)
    b=blocks(blocks.statistic==names(k),:);
    e=sum(b.absolute_error.^2); r=sum(b.reference_norm.^2); count=sum(b.entries);
    if r==0
        relative_error=NaN; % Undefined for an exactly zero reference.
    else
        relative_error=sqrt(e/r);
    end
    records{k}=struct('size_index',b.size_index(1),'seed',b.seed(1), ...
        'geometric_size',b.geometric_size(1),'statistic',names(k), ...
        'relative_error',relative_error,'entry_rms_error',sqrt(e/count), ...
        'reference_entry_rms',sqrt(r/count),'block_count',height(b));
end
output=struct2table(vertcat(records{:}));
end

function output = aggregate_sizes(seed_metrics)
records={}; names=unique(seed_metrics.statistic,'stable');
for size_index=unique(seed_metrics.size_index).'
    for k=1:numel(names)
        b=seed_metrics(seed_metrics.size_index==size_index & seed_metrics.statistic==names(k),:);
        count=height(b);
        rec=struct('size_index',size_index,'geometric_size',b.geometric_size(1), ...
            'statistic',names(k),'seed_count',count,'mean_relative_error',mean(b.relative_error), ...
            'se_relative_error',std(b.relative_error)/sqrt(count), ...
            'mean_entry_rms_error',mean(b.entry_rms_error), ...
            'se_entry_rms_error',std(b.entry_rms_error)/sqrt(count), ...
            'reference_entry_rms',b.reference_entry_rms(1));
        records{end+1,1}=rec; %#ok<AGROW>
    end
end
output=struct2table(vertcat(records{:}));
end

function rows = covariance_sensitivity(amp, maps, size_index, seed, T)
records={};
for n=1:3
    for t=0:T
        B=amp.B{n,t+1}; K=amp.S{n,t+1}; actual=amp.X{n,t+2};
        omitted=iclrexp.denoise_rows(B,zeros(size(K)),maps{n});
        rec=struct('size_index',size_index,'seed',seed,'mode',n,'time',t, ...
            'per_entry_rms_change',norm(actual-omitted,'fro')/sqrt(numel(actual)), ...
            'relative_change',norm(actual-omitted,'fro')/max(norm(actual,'fro'),eps));
        records{end+1,1}=rec; %#ok<AGROW>
    end
end
rows=struct2table(vertcat(records{:}));
end

function rows = recovery_rows(h, size_index, seed, T, core)
records = cell(T+2,1); P=cellfun(@(a) size(a,1),h.Saa);
zero_loss=sum(cellfun(@trace,h.Saa))/sum(P);
for t=0:T+1
    mode_mse=zeros(3,1);
    for n=1:3
        mode_mse(n)=trace(h.Saa{n}-2*h.M{n,t+1}+h.Q{n,t+1,t+1})/P(n);
    end
    self=cell(3,1);
    for n=1:3, self{n}=h.Q{n,t+1,t+1}; end
    signal_power=tensor_contraction_power(core,h.Saa);
    estimate_power=tensor_contraction_power(core,self);
    cross_power=tensor_contraction_power(core,h.M(:,t+1));
    tensor_mse=signal_power+estimate_power-2*cross_power;
    assert(tensor_mse>=-1e-10*max(1,signal_power),'Negative reconstruction MSE.');
    tensor_mse=max(0,tensor_mse);
    records{t+1}=struct('size_index',size_index,'seed',seed,'time',t, ...
        'mse',sum(P.*mode_mse)/sum(P),'mode1_mse',mode_mse(1), ...
        'mode2_mse',mode_mse(2),'mode3_mse',mode_mse(3),'zero_mse',zero_loss, ...
        'tensor_mse',tensor_mse,'tensor_nrmse',sqrt(tensor_mse/signal_power), ...
        'tensor_signal_power',signal_power);
end
rows=struct2table(vertcat(records{:}));
end

function value=tensor_contraction_power(core,moments)
% Sum C_p C_r prod_n moments_n[p_n,r_n], normalized per ambient entry.
value=sum(iclrexp.core_map(core,moments,1,1).*moments{1},'all');
end
