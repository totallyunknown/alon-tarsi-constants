# Build of the preprint with Tectonic (https://tectonic-typesetting.github.io; it fetches the LaTeX packages on first
# use). `make` writes ../The-Alon-Tarsi-constants-of-orders-11-to-16.pdf, intermediates go to build/.

TECTONIC ?= tectonic
OUT      ?= ../The-Alon-Tarsi-constants-of-orders-11-to-16.pdf
SOURCES  := main.tex pubpaper.sty $(wildcard sections/*.tex) $(wildcard figures/*.tex) $(wildcard *.bib)

.PHONY: all pdf clean arxiv

all: pdf
pdf: $(OUT)

$(OUT): $(SOURCES)
	@mkdir -p build
	$(TECTONIC) -X compile --keep-logs --outdir build -Z deterministic-mode main.tex
	cp build/main.pdf $(OUT)

# arXiv source bundle ../arxiv.tar.gz: main.tex, sections/, figures/, pubpaper.sty and the BibTeX output main.bbl
# (arXiv does not run BibTeX), with full-line comments removed. arXiv compiles it with pdflatex.
arxiv: $(SOURCES)
	@mkdir -p build
	$(TECTONIC) -X compile --keep-logs --keep-intermediates --outdir build -Z deterministic-mode main.tex
	rm -rf build/arxiv && mkdir -p build/arxiv/sections build/arxiv/figures
	for f in main.tex pubpaper.sty $(wildcard sections/*.tex) $(wildcard figures/*.tex); do \
	  sed '/^[[:space:]]*%/d' $$f > build/arxiv/$$f; done
	cp build/main.bbl build/arxiv/
	tar -czf ../arxiv.tar.gz -C build/arxiv .
	@echo "arXiv bundle: ../arxiv.tar.gz"; tar -tzf ../arxiv.tar.gz

clean:
	rm -rf build
