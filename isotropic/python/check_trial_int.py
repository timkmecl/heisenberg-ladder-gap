"""Exact integer check of the Lean hypothesis `TrialInequality`.

Mirrors `Models/HeisenbergLadderTrial.lean` (CertifiedGaps, with this repository's patches):
reads the integer tensors from `Models/HeisenbergLadderTrialData.lean` itself, builds

    A'_(r,s) = A_r B_s                                  (cellTensor)
    T = sum_c A'_c (x) A'_c                             (MPS.transfer)
    O = sum_{p,q} bondI[p,q] (A'_p1 A'_p2) (x) (A'_q1 A'_q2)   (MPS.insertion)

and checks  100000 * Tr(T^30 O) < -924856 * Tr(T^32)  in exact integers (python-flint).
That is the energy per rung U / (8 V) of the 64-rung trial state below -1.15607.

Usage: python3 check_trial_int.py path/to/HeisenbergLadderTrialData.lean     (about 1 minute)
"""
import re, sys, itertools, flint

src = open(sys.argv[1]).read()
def raw(name):
    body = re.search(r'def ' + name + r' : Array Nat := #\[(.*?)\]', src, re.S).group(1)
    v = [int(x) - 8192 for x in body.replace('\n', ' ').split(',') if x.strip()]
    assert len(v) == 4096
    return v
rawA, rawB = raw('rawA'), raw('rawB')

R = [(0, 0), (0, 1), (1, 0), (1, 1)]          # Rung = (leg 0, leg 1), 0 = up
C = [(r, s) for r in R for s in R]            # cell = two rungs
D = 32
def tensor(v, r):                             # tensorA / tensorB
    s = 2 * r[0] + r[1]
    return flint.fmpz_mat(D, D, [v[128 * a + 32 * s + b] for a in range(D) for b in range(D)])

# bondI, literally as in Lean
sgI = lambda s: 1 if s == 0 else -1
def exI(p, q):
    if p == q: return sgI(p[0]) * sgI(p[1])
    return 2 if q == (p[1], p[0]) else 0
kdI = lambda x, y: 1 if x == y else 0
def legI(r, s, t, u):
    return (exI((r[0], s[0]), (t[0], u[0])) * (kdI(r[1], t[1]) * kdI(s[1], u[1]))
            + kdI(r[0], t[0]) * kdI(s[0], u[0]) * exI((r[1], s[1]), (t[1], u[1])))
def cellI(c, e):
    return legI(c[0], c[1], e[0], e[1]) + exI(c[0], e[0]) * kdI(c[1], e[1]) + kdI(c[0], e[0]) * exI(c[1], e[1])
def bondI(p, q):
    return cellI(p[0], q[0]) * kdI(p[1], q[1]) + kdI(p[0][0], q[0][0]) * kdI(p[1][1], q[1][1]) * legI(p[0][1], p[1][0], q[0][1], q[1][0])

Ap = {c: tensor(rawA, c[0]) * tensor(rawB, c[1]) for c in C}          # cellTensor
def kron(X, Y):
    return flint.fmpz_mat(D * D, D * D, [X[i, j] * Y[k, l] for i in range(D) for k in range(D)
                                          for j in range(D) for l in range(D)])
T = flint.fmpz_mat(D * D, D * D)
for c in C:
    T = T + kron(Ap[c], Ap[c])
T2 = T * T; T4 = T2 * T2; T8 = T4 * T4; T16 = T8 * T8; T30 = T16 * T8 * T4 * T2
V = sum(T30[i, j] * T2[j, i] for i in range(D * D) for j in range(D * D))      # Tr T^32
# U = Tr(T^30 O) = sum_{p,q} bondI(p,q) sum_{ijkl} Z_p[j,i] T30[(i,k),(j,l)] Z_q[l,k]
pairs = [(c1, c2) for c1 in C for c2 in C]
Z = {p: Ap[p[0]] * Ap[p[1]] for p in pairs}
M = flint.fmpz_mat(D * D, D * D, [T30[i * D + k, j * D + l] for i in range(D) for j in range(D)
                                  for k in range(D) for l in range(D)])
Zt = flint.fmpz_mat(len(pairs), D * D, [Z[p][j, i] for p in pairs for i in range(D) for j in range(D)])
G = Zt * M * Zt.transpose()
U = 0
for a, p in enumerate(pairs):
    for b, q in enumerate(pairs):
        w = bondI(p, q)
        if w:
            U += w * G[a, b]
U, V = int(U), int(V)
print('energy per rung U/(8V) =', U / (8 * V))
print('V > 0:', V > 0)
ok = 100000 * U < -924856 * V
print('TrialInequality (100000*U < -924856*V):', ok)
sys.exit(0 if ok else 1)
