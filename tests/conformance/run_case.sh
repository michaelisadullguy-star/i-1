#!/bin/sh
# run_case.sh 'IMPL<TAB>ID<TAB>ARGS' -- one conformance case on one core: the standard output, the exit status and the error stream must be those recorded in
# expected/ID.out, ID.rc and ID.err.
# Prints  ok ID  or  FAIL ID  and the first lines of the difference.  No Python.
here=$(cd "$(dirname "$0")" && pwd -P); root=$(dirname "$(dirname "$here")")
TAB=$(printf '\t'); IFS=$TAB read -r impl id args <<EOT
$1
EOT
IFS=' 	
'
cd "$root" || exit 2
tmp=$(mktemp "${TMPDIR:-/tmp}/conf.XXXXXX") || exit 2
eval "set -- $args"
timeout "${CASE_TIMEOUT:-1800}" "$root/i1" --impl "$impl" "$@" >"$tmp" 2>"$tmp.e"
rc=$?
sed -E 's/^(pymo|i1|rustimo|cimo|compimo): //' "$tmp.e" >"$tmp.err"
msg=/dev/null; [ -f "$here/expected/$id.err" ] && msg=$here/expected/$id.err
want=0; [ -f "$here/expected/$id.rc" ] && want=$(cat "$here/expected/$id.rc")
if [ "$rc" = "$want" ] && cmp -s "$tmp" "$here/expected/$id.out" && cmp -s "$tmp.err" "$msg"; then echo "ok $id"; else
  echo "FAIL $id (exit $rc, want $want)"; (diff "$here/expected/$id.out" "$tmp"; diff "$msg" "$tmp.err") 2>&1 | head -4 | cut -c1-200 | sed 's/^/    /'
fi
rm -f "$tmp" "$tmp.e" "$tmp.err"
