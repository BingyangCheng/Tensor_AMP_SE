# Optional third-party dependencies

The reference figures and numerical summaries require only the packages in
`python/requirements-figures.txt`. The MATLAB simulations for Table 3 and
Tables 11–12 also require Tensor Toolbox. Only Tables 11–12 use external data.

## Tensor Toolbox for MATLAB

Get Tensor Toolbox from its [official distribution](https://www.tensortoolbox.org/)
and follow its installation instructions. Add the toolbox root to the MATLAB
path, or set `TENSOR_TOOLBOX_PATH` before starting MATLAB.

Both experiments used Tensor Toolbox 2.5. Obtain the toolbox separately.
The repository excludes the toolbox, its modified sources and its fast
Khatri-Rao wrapper. Keep the license and attribution notices that accompany
your distribution. The repository's MIT license applies to the authors'
own implementation and proofs. Other toolbox versions may change numerical
results, progress messages and timings.

For Table 3, the HOOI runner calls `tensor` and `tucker_als` and reads sweep
counts from the version 2.5 progress messages. To inspect the paired losses
without installing Tensor Toolbox, run
`python python/summarize_comparisons.py --reference --only hooi`.

The amino experiment uses `tensor`, `tenmat`, `ktensor`, `mttkrp` and `cp_als`.

The noisy-data ALS runner independently implements the standard normal
equations, using the toolbox's MTTKRP API and the version-2.5 normalization
convention. It does not distribute the original `cp_als.m` or the local
source-derived modification used for the reported timings. The separately
installed `cp_als` is used for the clean-tensor rank-three reference.

## Amino-acid fluorescence data

Obtain the MATLAB data through the
[dataset authors' page](https://ucphchemometrics.com/2023/05/04/amino-acids-fluorescence-data/)
and its [data download](https://sid.erda.dk/cgi-sid/ls.py?share_id=GHh6wOrLkN).
Extract `Amino acid fluorescence.zip`, then its nested `Amino_Acid_fluo.zip`.
Place `amino.mat` at `data/amino.mat`, or set `AMINO_DATA_PATH` to its full
path. Ignore the download's macOS metadata files. The dataset is not
redistributed in this archive.

Dataset attribution: samples measured by Claus A. Andersson; reference:
R. Bro, *PARAFAC: Tutorial and applications*, Chemometrics and Intelligent
Laboratory Systems 38 (1997), 149–171.

Required variables are `X`, `DimX`, and `y`; `DimX = [5, 201, 61]` and
`y` is 5-by-3. Use the MAT file in the nested archive named above. The
dataset page describes different dimensions (5-by-51-by-201), so check the
actual MAT variables. The runner validates their dimensions; do not reshape
a different dataset to force compatibility.

This experiment deliberately retains all entries, including scatter effects,
as an out-of-model robustness illustration. It does not apply the missing-entry
preprocessing discussed by the data authors.
