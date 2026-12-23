function root = repository_root()
%REPOSITORY_ROOT Resolve the checkout independently of the working directory.
package_dir = fileparts(mfilename('fullpath'));
root = fileparts(fileparts(package_dir));
end
