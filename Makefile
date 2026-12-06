.PHONY: pdf check check-ch26

check:
	lake build LeanBook Exercises Solutions Demos

check-ch26:
	lake exe cache get Mathlib.Data.Set.Image
	lake env python3 book/practice/ch26/check.py

pdf: check
	lake env python3 book/extract_snippets.py
	mkdir -p build/tex build/texmf-cache output/pdf
	cd book && TEXMFCACHE="$(CURDIR)/build/texmf-cache" TEXMFVAR="$(CURDIR)/build/texmf-cache" latexmk -lualatex -interaction=nonstopmode -halt-on-error -file-line-error -outdir=../build/tex -jobname=lean-math-vi main.tex
	cp build/tex/lean-math-vi.pdf output/pdf/lean-math-vi.pdf
