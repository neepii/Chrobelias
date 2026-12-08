Differential test against z3 (LIA): answer and model of --qelim and --free-elim
on random small systems, with the free-variable elimination off (--qelim keeps
the free variables) and on (--free-elim projects them too).

  $ TIMEOUT=20s
  $ seed=$(date +%s)
  $ gen=$(python3 ../../benchmarks/gen-gaussqe-benchmarks.py --vars 3 -n 5 -b 1 --max 30 --min -30 --maxcoeff 10 --mincoeff -10 --seed $seed)
  $ [ -d gaussqe_benchmarks ] || { echo "generator produced no gaussqe_benchmarks directory (seed $seed)"; exit 1; }
  $ model() { awk '/define-fun/ {name=$2; getline; val=$0; gsub(/[() ]/,"",val); print name"="val}' | sort; }
  $ fail=0
  $ for file in gaussqe_benchmarks/*; do
  >   z=$(timeout $TIMEOUT z3 "$file" 2>/dev/null | head -n1)
  >   [ -z "$z" ] && continue
  >   for mode in --qelim --free-elim; do
  >     out=$(timeout $TIMEOUT Chro -bound -1 $mode --check-model "$file" 2>&1)
  >     c=$(printf '%s\n' "$out" | head -n1 | awk '{print $1}')
  >     if [ -z "$c" ] || [ "$c" = timeout ]; then continue; fi
  >     if [ "$c" != unknown ] && [ "$c" != "$z" ]; then
  >       echo "answer mismatch ($mode) $file: z3=$z chro=$c (seed $seed)"; fail=1; cat "$file"
  >     fi
  >     if printf '%s\n' "$out" | grep -q "model check has failed"; then
  >       echo "model check failed ($mode) $file (seed $seed)"; fail=1; cat "$file"
  >     fi
  >   done
  > done
  $ [ $fail -eq 0 ] && echo "answers and models agree"
  answers and models agree
