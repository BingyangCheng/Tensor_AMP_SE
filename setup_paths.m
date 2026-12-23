function root = setup_paths()
%SETUP_PATHS Add the repository's MATLAB implementation and entry points.
% Run once per MATLAB session, or prefix each matlab -batch command with it.
root = fileparts(mfilename('fullpath'));
addpath(fullfile(root, 'matlab'));
addpath(fullfile(root, 'matlab', 'experiments'));
addpath(fullfile(root, 'matlab', 'analysis'));
addpath(fullfile(root, 'matlab', 'plotting'));
end
