function h = gaussian_mmse_history(dimensions, core, nu, rho, T)
%GAUSSIAN_MMSE_HISTORY Exact joint moments for Gaussian posterior-mean AMP.
% Row convention: x^{t+1} = b^t J^{t+1}, b^t = a Theta^t + u^t.
% U is independent of (a,x^0), with cross-time covariance K^{s,t}.
N=numel(dimensions); P=size(core); P(end+1:N)=1;
I=prod(dimensions)^(1/N); alpha=I./(nu*dimensions(:));
h.M=cell(N,T+2); h.Q=cell(N,T+2,T+2); h.K=cell(N,T+1,T+1);
h.J=cell(N,T+2); h.Theta=cell(N,T+1); h.Omega=cell(N,T+1);
h.MuA=cell(N,1); h.MuX=cell(N,T+2); h.Saa=cell(N,1);
h.Bmean=cell(N,T+1); h.Ucov=cell(N,T+1,T+1);
h.matching_error=0; h.closed_form_error=0; h.minimum_history_eigenvalue=Inf;
for n=1:N
    h.M{n,1}=rho*eye(P(n)); h.Q{n,1,1}=rho*eye(P(n));
    h.MuA{n}=zeros(1,P(n)); h.MuX{n,1}=zeros(1,P(n)); h.Saa{n}=eye(P(n));
end
for t=0:T
    for n=1:N
        h.Theta{n,t+1}=iclrexp.core_map(core,h.M(:,t+1),n,alpha(n));
        for s=0:t
            q=cell(N,1);
            for m=1:N, q{m}=h.Q{m,s+1,t+1}; end
            h.K{n,s+1,t+1}=iclrexp.core_map(core,q,n,alpha(n));
            h.K{n,t+1,s+1}=h.K{n,s+1,t+1}.';
        end
    end
    for n=1:N
        J=(eye(P(n))+h.K{n,t+1,t+1})\eye(P(n));
        theta=h.Theta{n,t+1}; h.J{n,t+2}=J;
        h.M{n,t+2}=theta*J;
        % The initialization contributes its planted correlation only:
        % E[(x^0)'u^t]=0, not an independent resampling assumption across t.
        h.Q{n,1,t+2}=h.M{n,1}.'*theta*J;
        h.Q{n,t+2,1}=h.Q{n,1,t+2}.';
        for s=0:t
            h.Q{n,s+2,t+2}=h.J{n,s+2}.' ...
                *(h.Theta{n,s+1}.'*theta+h.K{n,s+1,t+1})*J;
            h.Q{n,t+2,s+2}=h.Q{n,s+2,t+2}.';
        end
        h.matching_error=max(h.matching_error,norm(h.M{n,t+2}-h.Q{n,t+2,t+2},'fro'));
        h.closed_form_error=max(h.closed_form_error,norm(h.Q{n,t+2,t+2}-(eye(P(n))-J),'fro'));
        h.MuX{n,t+2}=zeros(1,P(n)); h.Bmean{n,t+1}=zeros(1,P(n));
        h.Omega{n,t+1}=zeros(P(n));
        if t>0
            q=cell(N,1);
            for m=1:N, q{m}=h.Q{m,t,t+1}; end
            for m=setdiff(1:N,n)
                h.Omega{n,t+1}=h.Omega{n,t+1}+iclrexp.core_derivative( ...
                    core,q,n,m,h.J{m,t+1},alpha(n));
            end
        end
        blocks=squeeze(h.K(n,1:t+1,1:t+1)); G=cell2mat(blocks);
        h.minimum_history_eigenvalue=min(h.minimum_history_eigenvalue,min(eig((G+G.')/2)));
    end
end
h.Ucov=h.K;
end
