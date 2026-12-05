.PHONY: pdf check

check:
	lake build LeanBook Exercises Solutions Demos

pdf: check
	lake env python3 book/extract_snippets.py
	mkdir -p build/tex build/texmf-cache output/pdf
	cd book && TEXMFCACHE="$(CURDIR)/build/texmf-cache" TEXMFVAR="$(CURDIR)/build/texmf-cache" latexmk -lualatex -interaction=nonstopmode -halt-on-error -file-line-error -outdir=../build/tex -jobname=lean-math-vi main.tex
	cp build/tex/lean-math-vi.pdf output/pdf/lean-math-vi.pdf
