function selected = mode_config(config, mode)
%MODE_CONFIG Accept either shared settings or one settings cell per mode.
if iscell(config)
    selected = config{mode};
else
    selected = config;
end
end
