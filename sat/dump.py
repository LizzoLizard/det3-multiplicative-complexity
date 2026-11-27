import sys, mc_sat as m
k, orbit, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
sb = len(sys.argv) < 5 or sys.argv[4] != "nosb"
u, v, _ = m.orbit_reps()[orbit]
e = m.Enc(k, (u, v), symbreak=sb)
for x in range(512): e.add_point(x)
cl = e.c.flush()
with open(out, "w") as f:
    f.write(f"p cnf {e.c.nv} {len(cl)}\n")
    for c in cl: f.write(" ".join(map(str, c)) + " 0\n")
print(out, e.c.nv, len(cl))
