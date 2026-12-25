.PHONY: all python lean
all: python lean
python:
	python3 scripts/verify_algebra.py
	python3 scripts/crossover_table.py
	python3 scripts/make_figure.py
lean:
	cd lean && lake update && lake exe cache get && lake build
