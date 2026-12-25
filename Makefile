# Makefile -- the i-1 language: three interpreters and a compiler of one specification, docs/spec (Pymo, Python: pymo/;  Rustimo, Rust:
# rustimo/;  Cimo, C: cimo/;  Compimo, the compiler: compimo/).
#
#   make            build Rustimo (build/rustimo) and Cimo (build/cimo), the ones whose compiler is found; Pymo needs no build
#   make rustimo    build Rustimo only (cargo);   make cimo   build Cimo only (a C compiler and libgc-dev)
#   make compimo    build Compimo, the compiler (cargo; at run time it needs a C compiler and libgc-dev); it is not part of `make`; then
#                   build/compimo prelude  compiles the prelude once
#   make install    ./install.sh  (PREFIX=... to choose the place; INSTALL_FLAGS='--pymo-only' etc.)
#   make test       the test suites on every implementation they support (tests/run_suites.py)
#   make conformance   the implementations on the shared cases of tests/conformance (tests/conformance/run.py)
#   make clean
PREFIX ?= $(HOME)/.local
INSTALL_FLAGS ?=
HAVE_CARGO := $(shell command -v cargo >/dev/null 2>&1 && echo yes)
HAVE_GC := $(shell echo 'int main(void) { return 0; }' | $${CC:-gcc} -include gc.h -fsyntax-only -x c - >/dev/null 2>&1 && echo yes)
SYSTEM := $(wildcard lib/*.imo) lib/MANIFEST docs/doc1.sbl docs/doc2.sbl

.PHONY: all rustimo cimo compimo install uninstall test conformance clean
all: $(if $(HAVE_CARGO),rustimo) $(if $(HAVE_GC),cimo)
	@if [ -z '$(HAVE_CARGO)$(HAVE_GC)' ]; then echo 'neither cargo nor a C compiler with libgc-dev found: only Pymo can be used'; fi

rustimo: build/rustimo

cimo: build/cimo

compimo: build/compimo

build/rustimo: $(wildcard rustimo/src/*.rs) rustimo/Cargo.toml $(SYSTEM)
	./rustimo/build.sh

build/cimo: $(wildcard cimo/src/[a-z]*.c) cimo/src/cimo.h cimo/gen_data.sh $(SYSTEM)
	./cimo/build.sh

build/compimo: $(wildcard compimo/src/*.rs) $(wildcard compimo/rt/*) compimo/Cargo.toml $(wildcard rustimo/src/*.rs) $(SYSTEM)
	./compimo/build.sh

install:
	./install.sh --prefix '$(PREFIX)' $(INSTALL_FLAGS)

uninstall:
	./install.sh --prefix '$(PREFIX)' --uninstall

test:
	@$(MAKE) --no-print-directory all
	python3 tests/run_suites.py

conformance:
	@$(MAKE) --no-print-directory all
	python3 tests/conformance/run.py

clean:
	rm -rf build rustimo/target
