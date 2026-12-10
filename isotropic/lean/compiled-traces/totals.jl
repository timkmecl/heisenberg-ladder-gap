# Independent evaluation of the integer totals W_{n,g} of the Lean statement `LadderTotals`
# (LadderStage3/Table.lean, Column.lean, Ints.lean). Exact Int128 arithmetic.
#
#   julia totals.jl 4 6        # n = 4, 6; all three twists
#   julia totals.jl 8 0        # n = 8, twist 1 only (g = 0, 1, 2 for 1, P, C)
#
# Definitions, as in Lean:
#   rung (a, b) = spins of legs 0, 1 (0 = up), code c = b + 2a; state x = sum_j c_j 4^j.
#   ex2(z)  = 4 S.S' with phase z on the flip (0,1) -> (1,0), conj(z) on the reverse.
#   bond(z) = 2 legE(z) + rungE (x) 1 + 1 (x) rungE  (= 8 (legs + rungs/2));  closing bond n-1 -> 0
#             carries z = 1, -1, w for the twists 1, P, C (w = e^{2 pi i/3}).
#   B = alpha I - sum_j bond_j,   alpha = 128 - ceil(12.93 n).
#   column rho: z <- floor(B z / 128) + q_j e_rho, j = 209, ..., 0, from z = 0, floors on both
#   coordinates of u + v w;  q_j = floor(2^92 v_j / sum v), v_j = 88^j 240!/j!.
#   W = sum over states x of |column(rep x)|^2, |u + v w|^2 = u^2 - u v + v^2,
#   rep x = least number in the orbit of x under shifts, reversal, spin flip, leg exchange.
using SparseArrays

# Eisenstein integers as (u, v) = u + v w,  w^2 = -1 - w
emul((a, b), (c, d)) = (a * c - b * d, a * d + b * c - b * d)
econj((u, v)) = (u - v, -v)
const PH = [(1, 0), (-1, 0), (0, 1)]

function ex2(z, p, q)  # p, q = (spin1, spin2)
    p == q && return p[1] == p[2] ? (1, 0) : (-1, 0)
    if p[1] == q[2] && p[2] == q[1]
        return q[1] == 0 ? (2 * z[1], 2 * z[2]) : 2 .* econj(z)
    end
    (0, 0)
end
eadd(x, y) = (x[1] + y[1], x[2] + y[2])
rungE(r, s) = ex2((1, 0), r, s)
function legE(z, p, q)  # p = (r1, r2), r = (a, b)
    t = (0, 0)
    if p[1][2] == q[1][2] && p[2][2] == q[2][2]
        t = eadd(t, ex2(z, (p[1][1], p[2][1]), (q[1][1], q[2][1])))
    end
    if p[1][1] == q[1][1] && p[2][1] == q[2][1]
        t = eadd(t, ex2(z, (p[1][2], p[2][2]), (q[1][2], q[2][2])))
    end
    t
end
function bondE(z, p, q)
    t = 2 .* legE(z, p, q)
    p[2] == q[2] && (t = eadd(t, rungE(p[1], q[1])))
    p[1] == q[1] && (t = eadd(t, rungE(p[2], q[2])))
    t
end
rung(c) = (c ÷ 2, c % 2)       # code -> (a, b)
code(r) = r[2] + 2r[1]
digit(x, j) = (x >> (2j)) & 3

"The matrices A, V of B = A + V w, as sparse Int128 matrices on 4^n states."
function thermal(n, g)
    d = 4^n
    alpha = 128 - cld(1293n, 100)
    I_ = Int[]; J_ = Int[]; A_ = Int128[]; V_ = Int128[]
    for x in 0:d-1
        diag = (Int128(alpha), Int128(0))
        for j in 0:n-1
            k = (j + 1) % n
            z = j == n - 1 ? PH[g+1] : (1, 0)
            p = (rung(digit(x, j)), rung(digit(x, k)))
            for c1 in 0:3, c2 in 0:3
                q = (rung(c1), rung(c2))
                e = bondE(z, p, q)
                e == (0, 0) && continue
                if q == p
                    diag = (diag[1] - e[1], diag[2] - e[2])
                else
                    y = x + (c1 - digit(x, j)) * 4^j + (c2 - digit(x, k)) * 4^k
                    # row x, column y gets -T(p, q)
                    push!(I_, x + 1); push!(J_, y + 1); push!(A_, -e[1]); push!(V_, -e[2])
                end
            end
        end
        push!(I_, x + 1); push!(J_, x + 1); push!(A_, diag[1]); push!(V_, diag[2])
    end
    sparse(I_, J_, A_, d, d), sparse(I_, J_, V_, d, d)
end

function coeffs()
    v = [big(88)^j * (factorial(big(240)) ÷ factorial(big(j))) for j in 0:240]
    den = sum(v)
    [Int128(big(2)^92 * v[j+1] ÷ den) for j in 0:209]
end

"Orbit-minimum representative of every state."
function reps(n)
    d = 4^n
    digs(x) = [digit(x, j) for j in 0:n-1]
    num(ds) = sum(ds[j+1] * 4^j for j in 0:n-1)
    flip(c) = 3 - c
    swap(c) = let (a, b) = rung(c); code((b, a)) end
    rep = zeros(Int, d)
    for x in 0:d-1
        ds = digs(x); best = x
        for k in 0:n-1, r in (false, true), f in (false, true), s in (false, true)
            e = circshift(ds, -k)
            r && (e = reverse(e))
            f && (e = flip.(e))
            s && (e = swap.(e))
            best = min(best, num(e))
        end
        rep[x+1] = best
    end
    rep
end

fld128(x) = fld(x, Int128(128))

function total(n, g; chunk = 400)
    A, V = thermal(n, g)
    q = coeffs()
    rep = reps(n)
    d = 4^n
    cnt = zeros(Int, d); for r in rep; cnt[r+1] += 1; end
    cols = findall(>(0), cnt)          # 1-based state numbers of the representatives
    W = big(0)
    for c0 in 1:chunk:length(cols)
        cs = cols[c0:min(c0 + chunk - 1, end)]
        m = length(cs)
        U = zeros(Int128, d, m); Vv = zeros(Int128, d, m)
        for j in 209:-1:0
            if g == 2
                U, Vv = fld128.(A * U - V * Vv), fld128.(V * U + A * Vv - V * Vv)
            else
                U = fld128.(A * U)
            end
            for (i, c) in enumerate(cs); U[c, i] += q[j+1]; end
        end
        for (i, c) in enumerate(cs)
            s = big(0)
            @inbounds for x in 1:d
                u = big(U[x, i]); v = big(Vv[x, i])
                s += u^2 - u * v + v^2
            end
            W += cnt[c] * s
        end
    end
    W
end

ns = parse.(Int, ARGS)
if length(ns) == 2 && ns[1] == 8
    gs = [ns[2]]; ns = [8]
else
    gs = [0, 1, 2]
end
for n in ns, g in gs
    t = @elapsed W = total(n, g)
    println("n=$n g=$g W=$W  ($(round(t, digits=1)) s)"); flush(stdout)
end
