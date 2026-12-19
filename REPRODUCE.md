# Rebuild the manuscript and figures

Run these commands at the repository root (TeX Live with pdfLaTeX):

```sh
pdflatex -halt-on-error edge-memory.tex
pdflatex -halt-on-error edge-memory.tex
```

To verify the Figure 3 coordinates, install Python with SciPy and mpmath, then run:

```sh
cd figures
python3 sample-airy.py --check
```

To regenerate the coordinates and redraw the vector figures, run
`python3 sample-airy.py` and `pdflatex -halt-on-error figures.tex`
from that same folder, then rebuild the paper.
