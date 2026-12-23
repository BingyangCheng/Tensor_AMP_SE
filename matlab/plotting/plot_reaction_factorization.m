function plot_reaction_factorization(tag)
%PLOT_REACTION_FACTORIZATION Plot timing and speedup summaries.

root_dir = iclrexp.repository_root();
table_path = fullfile(root_dir, 'results', 'tables', ...
    ['reaction_factorization_summary_', char(tag), '.csv']);
if ~isfile(table_path)
    error('Summary table not found: %s', table_path);
end
summary = readtable(table_path);

figure_handle = figure('Color', 'w', 'Position', [100, 100, 940, 360]);
layout = tiledlayout(1, 2, 'TileSpacing', 'compact', ...
    'Padding', 'compact');

nexttile;
errorbar(summary.geometric_size, summary.mean_direct_seconds, ...
    summary.se_direct_seconds, '-o', 'LineWidth', 1.6, ...
    'MarkerSize', 5, 'Color', [0.16, 0.42, 0.68]);
hold on;
errorbar(summary.geometric_size, summary.mean_factorized_seconds, ...
    summary.se_factorized_seconds, '-s', 'LineWidth', 1.6, ...
    'MarkerSize', 5, 'Color', [0.85, 0.37, 0.13]);
set(gca, 'YScale', 'log');
xlabel('Geometric mean dimension');
ylabel('Reaction time (s)');
legend({'Row-explicit', 'Factorized'}, ...
    'Location', 'northwest', 'Box', 'off');
grid on;
box on;

nexttile;
errorbar(summary.geometric_size, summary.mean_speedup, ...
    summary.se_speedup, '-o', 'LineWidth', 1.6, ...
    'MarkerSize', 5, 'Color', [0.25, 0.58, 0.33]);
xlabel('Geometric mean dimension');
ylabel('Reaction speedup');
grid on;
box on;

title(layout, 'Exact factorization of the Onsager reaction', ...
    'FontWeight', 'normal');
set(findall(figure_handle, '-property', 'FontName'), ...
    'FontName', 'Helvetica');
set(findall(figure_handle, '-property', 'FontSize'), 'FontSize', 10);

figure_dir = fullfile(root_dir, 'results', 'figures');
if ~isfolder(figure_dir), mkdir(figure_dir); end
base = fullfile(figure_dir, ['reaction_factorization_', char(tag)]);
exportgraphics(figure_handle, [base, '.pdf'], 'ContentType', 'vector');
exportgraphics(figure_handle, [base, '.png'], 'Resolution', 300);
close(figure_handle);
end
