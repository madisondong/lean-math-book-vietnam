.PHONY: pdf

pdf:
	lake build
	python3 book/extract_snippets.py
	mkdir -p build/tex build/texmf-cache output/pdf
	cd book && TEXMFCACHE="$(CURDIR)/build/texmf-cache" TEXMFVAR="$(CURDIR)/build/texmf-cache" latexmk -lualatex -interaction=nonstopmode -halt-on-error -file-line-error -outdir=../build/tex -jobname=chuong-01 main.tex
	cp build/tex/chuong-01.pdf output/pdf/chuong-01.pdf
