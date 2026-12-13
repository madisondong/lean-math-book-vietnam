.PHONY: pdf check check-ch26

build_book = cd book && TEXMFCACHE="$(CURDIR)/build/texmf-cache" TEXMFVAR="$(CURDIR)/build/texmf-cache" latexmk -lualatex -interaction=nonstopmode -halt-on-error -file-line-error -outdir=../build/tex -jobname=$(1) $(2)

check:
	lake build LeanBook Exercises Solutions Demos

check-ch26:
	lake exe cache get Mathlib.Data.Set.Image
	lake env python3 book/practice/ch26/check.py

pdf: check
	lake env python3 book/extract_snippets.py
	mkdir -p build/tex build/texmf-cache output/pdf
	$(call build_book,lean-math-vi,main.tex)
	$(call build_book,chuong-01,chapter-one.tex)
	cp build/tex/lean-math-vi.pdf build/tex/chuong-01.pdf output/pdf/
