function portable_path = portable_config_path(config_path)
%PORTABLE_CONFIG_PATH Return a repository-relative config path.

[~, name, extension] = fileparts(config_path);
portable_path = fullfile('configs', [name, extension]);
portable_path = strrep(portable_path, filesep, '/');
end
