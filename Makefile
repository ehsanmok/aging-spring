# Reproduce everything:  make check figures paper lean
.PHONY: all check figures paper lean
all: check figures paper lean

# exact and numerical tests of the predictions; every script exits with an error if a check fails
check:
	python3 scripts/verify_algebra.py
	python3 scripts/crossover_table.py
	python3 scripts/three_classes.py
	python3 scripts/last_swing.py
	python3 scripts/chaos.py

# figures of the paper and of the README
figures:
	python3 scripts/make_figures.py
	python3 scripts/make_readme_figures.py

# needs a TeX distribution with latexmk; the fixed date makes the PDF reproducible
paper:
	cd paper && SOURCE_DATE_EPOCH=1798156800 FORCE_SOURCE_DATE=1 latexmk -pdf -interaction=nonstopmode -halt-on-error last-swing.tex

# needs elan; downloads several GB of prebuilt Mathlib
lean:
	cd lean && lake exe cache get && lake build
