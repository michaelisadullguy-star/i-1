#!/bin/sh
# install.sh -- install the i-1 language: Pymo (the Python interpreter), Rustimo (the Rust interpreter), Cimo (the C interpreter),
# Compimo (the compiler), or any of them.
#
#   ./install.sh [--prefix DIR] [--all | --pymo-only | --rustimo-only | --cimo-only | --compimo-only]
#                [--default pymo|rustimo|cimo|compimo|auto] [--link] [--uninstall]
#
#   --prefix DIR     where to install (default: $PREFIX, else ~/.local):   DIR/bin/{i1,pymo,rustimo,cimo,compimo}   DIR/share/i1/
#   --all            (default) every implementation that can be built here: Pymo (python3), Rustimo (cargo), Cimo (a C compiler and
#                    libgc-dev), Compimo (cargo, a C compiler and libgc-dev); the others get a notice, not an error
#   --pymo-only      only Pymo (needs python3)
#   --rustimo-only   only Rustimo (needs cargo and rustc >= 1.70; no crates are downloaded); the executable is self-contained
#   --cimo-only      only Cimo (needs a C compiler and the Boehm collector, libgc-dev); the prelude is built into the executable
#   --compimo-only   only Compimo (needs cargo; at run time a C compiler and libgc-dev)
#   --default X      what  i1  uses when neither --impl nor $I1_IMPL says otherwise:
#                    pymo, rustimo, cimo, compimo, or auto (default: the first of rustimo, cimo and pymo that is installed)
#   --link           do not copy the data directory, link it to this checkout (a development install)
#   --uninstall      remove what an installation under the same prefix put there
#
# After installation
#   i1 run examples/hello.hum.imo                   the default implementation
#   i1 --impl pymo    run examples/hello.hum.imo    Pymo     (--impl py)
#   i1 --impl rustimo run examples/hello.hum.imo    Rustimo  (--impl rs)
#   i1 --impl cimo    run examples/hello.hum.imo    Cimo     (--impl c)
#   i1 --impl compimo run examples/hello.hum.imo    Compimo
#   i1 --impl all     run examples/hello.hum.imo    all the interpreters; the output is printed once if they agree (else status 3 and a diff)
#   pymo ...  /  rustimo ...  /  cimo ...  /  compimo ...        one of them directly
set -e

here=$(cd "$(dirname "$0")" && pwd -P)
prefix=${PREFIX:-$HOME/.local}
mode=all
default=auto
link=no
uninstall=no

while [ $# -gt 0 ]; do
  case $1 in
    --prefix) prefix=$2; shift 2 ;;
    --prefix=*) prefix=${1#--prefix=}; shift ;;
    --pymo-only|--python-only) mode=pymo; shift ;;
    --rustimo-only|--rust-only) mode=rustimo; shift ;;
    --cimo-only) mode=cimo; shift ;;
    --compimo-only) mode=compimo; shift ;;
    --all) mode=all; shift ;;
    --default) default=$2; shift 2 ;;
    --default=*) default=${1#--default=}; shift ;;
    --link) link=yes; shift ;;
    --uninstall) uninstall=yes; shift ;;
    -h|--help) awk 'NR > 1 && /^#/ { sub(/^# ?/, ""); print; next } NR > 1 { exit }' "$0"; exit 0 ;;
    *) echo "install.sh: unknown option $1 (see --help)" >&2; exit 2 ;;
  esac
done
case $default in
  py|pymo) default=pymo ;;
  rs|rustimo) default=rustimo ;;
  c|cimo) default=cimo ;;
  compimo|auto) ;;
  *) echo "install.sh: --default takes pymo, rustimo, cimo, compimo or auto" >&2; exit 2 ;;
esac

bin=$prefix/bin
share=$prefix/share/i1

if [ "$uninstall" = yes ]; then
  for x in i1 pymo rustimo cimo compimo; do rm -f "$bin/$x"; done
  if [ -h "$share" ]; then rm -f "$share"; else rm -rf "$share"; fi
  echo "removed i1, pymo, rustimo, cimo, compimo from $bin and $share"
  exit 0
fi

# ---------------------------------------------------------------- what can be installed here
have_py=no; have_cargo=no; have_gc=no
if command -v python3 >/dev/null 2>&1 && python3 -c 'import sys; sys.exit(0 if sys.version_info >= (3, 8) else 1)' 2>/dev/null; then have_py=yes; fi
if command -v cargo >/dev/null 2>&1 && command -v rustc >/dev/null 2>&1; then have_cargo=yes; fi
if echo 'int main(void) { return 0; }' | ${CC:-gcc} -include gc.h -fsyntax-only -x c - >/dev/null 2>&1; then have_gc=yes; fi

want() { [ "$mode" = all ] || [ "$mode" = "$1" ]; }
want_pymo=no; want_rustimo=no; want_cimo=no; want_compimo=no
missing() {           # missing NAME TITLE WHAT: an error when it was asked for by name, else a notice
  if [ "$mode" = "$1" ]; then echo "install.sh: $3 was not found: $2 cannot be installed" >&2; exit 1; fi
  echo "notice: $3 was not found: $2 is not installed" >&2
}
if want pymo; then if [ "$have_py" = yes ]; then want_pymo=yes; else missing pymo Pymo 'python3 (3.11 or newer)'; fi; fi
if want rustimo; then if [ "$have_cargo" = yes ]; then want_rustimo=yes; else missing rustimo Rustimo 'cargo'; fi; fi
if want cimo; then if [ "$have_gc" = yes ]; then want_cimo=yes; else missing cimo Cimo 'a C compiler with libgc-dev'; fi; fi
if want compimo; then
  if [ "$have_cargo" = yes ] && [ "$have_gc" = yes ]; then want_compimo=yes; else missing compimo Compimo 'cargo together with a C compiler and libgc-dev'; fi
fi
if [ "$want_pymo" = yes ] && ! python3 -c 'import sys; sys.exit(0 if sys.version_info >= (3, 11) else 1)' 2>/dev/null; then
  echo "notice: Pymo is tested on Python 3.11 and newer; $(python3 --version 2>&1) may work but is untested" >&2
fi
case $want_pymo$want_rustimo$want_cimo$want_compimo in *yes*) ;; *) echo "install.sh: nothing to install" >&2; exit 1 ;; esac

mkdir -p "$bin" "$share"

# ---------------------------------------------------------------- the data directory (also Pymo itself)
if [ "$link" = yes ]; then
  rm -rf "$share"; ln -s "$here" "$share"
else
  for d in pymo lib docs examples; do rm -rf "$share/$d"; cp -R "$here/$d" "$share/$d"; done
  find "$share" -name __pycache__ -type d -prune -exec rm -rf {} + 2>/dev/null || true
  for f in README.md LICENSE COMMERCIAL.md; do [ -f "$here/$f" ] && cp "$here/$f" "$share/$f"; done
fi

# ---------------------------------------------------------------- Pymo, the Python interpreter
if [ "$want_pymo" = yes ]; then
  cat > "$bin/pymo" <<EOF
#!/bin/sh
# pymo -- Pymo, the Python interpreter of i-1 (python3 pymo/i1.py)
exec "\${I1_PYTHON:-python3}" "$share/pymo/i1.py" "\$@"
EOF
  chmod +x "$bin/pymo"
  echo "installed Pymo, the Python interpreter: $bin/pymo"
fi

# ---------------------------------------------------------------- the executables
build() {             # build NAME TITLE: with its build script, then copy the executable
  echo "building $2 ..."
  if [ "$1" = cimo ]; then ( cd "$here" && ./cimo/build.sh ); else ( cd "$here" && "./$1/build.sh" --quiet ); fi
  [ -x "$here/build/$1" ] || { echo "install.sh: the build did not produce $here/build/$1" >&2; exit 1; }
  cp "$here/build/$1" "$bin/$1"; chmod +x "$bin/$1"
  echo "installed $2: $bin/$1"
}
if [ "$want_rustimo" = yes ]; then build rustimo "Rustimo, the Rust interpreter"; fi
if [ "$want_cimo" = yes ]; then build cimo "Cimo, the C interpreter"; fi
if [ "$want_compimo" = yes ]; then build compimo "Compimo, the compiler"; fi

# ---------------------------------------------------------------- the dispatcher and the default
cp "$here/i1" "$bin/i1"; chmod +x "$bin/i1"
case $default in
  auto) rm -f "$share/impl" ;;
  *)    if [ -h "$share" ]; then echo "notice: --link and --default together: the default is not written (set I1_IMPL instead)" >&2
        else echo "$default" > "$share/impl"; fi ;;
esac

echo
echo "installed under $prefix:  $bin/i1  (dispatcher)"
if [ "$want_pymo" = yes ]; then echo "   Pymo    : $bin/pymo        python3 pymo/i1.py"; fi
if [ "$want_rustimo" = yes ]; then echo "   Rustimo : $bin/rustimo"; fi
if [ "$want_cimo" = yes ]; then echo "   Cimo    : $bin/cimo"; fi
if [ "$want_compimo" = yes ]; then echo "   Compimo : $bin/compimo     run  compimo prelude  once: it compiles the standard library"; fi
case ":$PATH:" in *":$bin:"*) ;; *) echo "note: $bin is not on your PATH" ;; esac
echo "try:  i1 run $share/examples/hello.hum.imo        (choose with --impl pymo|rustimo|cimo|compimo|all or I1_IMPL)"
