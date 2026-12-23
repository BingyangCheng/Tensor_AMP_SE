function [config, config_path] = load_config(config_path)
%LOAD_CONFIG Decode an experiment JSON file and return its absolute path.

if nargin < 1 || isempty(config_path)
    config_path = fullfile(iclrexp.repository_root(), 'configs', 'paper.json');
end

if ~isfile(config_path)
    repository_path = fullfile(iclrexp.repository_root(), config_path);
    if isfile(repository_path)
        config_path = repository_path;
    end
end
if ~isfile(config_path)
    error('Configuration file not found: %s', config_path);
end

config_path = char(java.io.File(config_path).getCanonicalPath());
config = jsondecode(fileread(config_path));
end
