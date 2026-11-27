#!/bin/sh
# Compile the certificate checker (RunCert.lean and its imports) to a native executable without Lake.
# Prints the path of the executable. On Linux `lake build runcert` does the same thing.
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
L=$(dirname "$(dirname "$(readlink -f "$(command -v lean)")")")
n="$root/.native"; mkdir -p "$n"; export LEAN_PATH="$n"
cc=${CC:-cc}
objs=""
for m in FrozenShells FreezeMovies CandyKnots CollisionLaw MaskRecovery Det3Five Elim WalshOn Pull Table Checker Produce RunCert; do
  if [ ! -f "$n/$m.o" ] || [ "$root/lean/$m.lean" -nt "$n/$m.o" ]; then
    (cd "$root/lean" && lean -o "$n/$m.olean" -c "$n/$m.c" "$m.lean" >/dev/null)
    "$cc" -O3 -I "$L/include" -fwrapv -w -c "$n/$m.c" -o "$n/$m.o"
  fi
  objs="$objs $n/$m.o"
done
# shellcheck disable=SC2086
"$cc" -o "$n/runcert" $objs -L "$L/lib/lean" -lleanshared -Wl,-rpath,"$L/lib/lean"
echo "$n/runcert"
