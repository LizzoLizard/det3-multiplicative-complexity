#!/bin/sh
# usage: run_all.sh K [jobs]  -> results/kK_orbitN.json, logs in results/kK_orbitN.log
k=$1; jobs=${2:-10}
mkdir -p results
seq 0 13 | xargs -P "$jobs" -I{} sh -c "python3 mc_sat.py --k $k --orbit {} > results/k${k}_orbit{}.json 2> results/k${k}_orbit{}.log"
