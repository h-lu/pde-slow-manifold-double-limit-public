# Reproduction of mathematical checks

The scripts are the public mathematical checks extracted from the frozen final archive, with generic filenames and no author/reviewer working data. They use only finite formulas, the published LaTeX and preserved tables. They do not assert a numerical proof of the infinite-dimensional results.

Requirements: Python 3 with numpy, scipy, sympy, mpmath. Run from this directory (without Python `-O`):

```sh
python3 checks/evidence.py --verify
python3 checks/finite_algebra.py --verify
python3 checks/entrance_algebra.py
python3 checks/figures.py
```

To rebuild the paper, copy `../paper/fold.tex` to an empty directory and run pdfLaTeX three times, with `SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1`, `-no-shell-escape -halt-on-error -interaction=nonstopmode -jobname=fold` and the argument `\pdftrailerid{}\input{fold.tex}`. The manuscript is self-contained, including all diagrams and bibliography. The archived PDF is the exact final author version verified by independent internal review.
