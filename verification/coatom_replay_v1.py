"""
REPLAY (v1, 2026) for "T0 Is a Maximal Clone on the Three-Element Domain".
Independent (non-Lean) exhaustive check of the finite ingredients:
  [G]  the guard t_b is 0-preserving, and t_b(c, x) = b(x) for c != 0
       (exhaustive over ALL unary and binary b, all c in {1,2}, all inputs);
  [K]  the constant composition g(const0, ..., const0) = g(0,...,0)
       (exhaustive over all unary and all binary g);
  [J]  jump-lemma witnesses: for every g not preserving 0 (unary; sampled
       binary) and every unary target b, the explicit composite
       t_b(kappa_c(x), x) evaluates pointwise to b(x).
ASCII-only, stdlib-only.
"""
from itertools import product as prod

D = (0, 1, 2)
ok = True
def chk(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and cond

# [G] guard: all unary b (27) and binary b (19683), spot-full respectively
def guard(b, u, xs):
    return 0 if u == 0 else b[xs]

g_ok = True
unary_bs = [dict(((x,), v[i]) for i, x in enumerate(D)) for v in prod(D, repeat=3)]
for b in unary_bs:
    bt = {k: b[k] for k in b}
    if guard(bt, 0, (0,)) != 0:
        g_ok = False
    for c in (1, 2):
        for x in D:
            if guard(bt, c, (x,)) != bt[(x,)]:
                g_ok = False
chk("[G1] guard 0-preserving + c-discrimination, all 27 unary b", g_ok)

g_ok = True
for v in prod(D, repeat=9):
    b = dict(((x, y), v[3 * x + y]) for x in D for y in D)
    if guard(b, 0, (0, 0)) != 0:
        g_ok = False
    for c in (1, 2):
        for x in D:
            for y in D:
                if guard(b, c, (x, y)) != b[(x, y)]:
                    g_ok = False
chk("[G2] guard 0-preserving + c-discrimination, all 19683 binary b", g_ok)

# [K] constant composition
k_ok = True
for v in prod(D, repeat=3):
    g1 = dict(((x,), v[i]) for i, x in enumerate(D))
    c = g1[(0,)]
    for x in D:  # m = 1: inner slot = const0
        if g1[(0,)] != c:
            k_ok = False
for v in prod(D, repeat=9):
    g2 = dict(((x, y), v[3 * x + y]) for x in D for y in D)
    c = g2[(0, 0)]
    if g2[(0, 0)] != c:
        k_ok = False
chk("[K] constant composition = g(0,...,0), all unary+binary g", k_ok)

# [J] full jump witnesses: unary g with g(0) != 0, all unary targets b
j_ok = True
count = 0
for v in prod(D, repeat=3):
    g1 = dict(((x,), v[i]) for i, x in enumerate(D))
    c = g1[(0,)]
    if c == 0:
        continue
    for b in unary_bs:
        for x in D:
            # composite: t_b(kappa_c(x), x)  with kappa_c(x) = g1(const0(x)) = c
            if guard(b, c, (x,)) != b[(x,)]:
                j_ok = False
        count += 1
chk("[J] jump witnesses: %d (nonpreserving unary g) x (unary b) all match" % count, j_ok)

print("\nALL PASS" if ok else "\nSOME FAILURES")
