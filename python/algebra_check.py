"""Exact (sympy) checks of the model-specific facts needed to transfer Prop. 'Spatial transfer' and
Lemma 'Sector moments' (OpenAI 268, transfer.tex) from the spin-1 chain to the two-leg spin-1/2 ladder."""
import sympy as sp, itertools
I=sp.I; h=sp.Rational(1,2); r2=sp.sqrt(2)
sx=sp.Matrix([[0,h],[h,0]]); sy=sp.Matrix([[0,-I*h],[I*h,0]]); sz=sp.Matrix([[h,0],[0,-h]]); E=sp.eye(2)
kron=sp.kronecker_product
S1=[kron(s,E) for s in (sx,sy,sz)]; S2=[kron(E,s) for s in (sx,sy,sz)]
# magic (Bell) basis, columns: |uu>,|ud>,|du>,|dd>
uu,ud,du,dd=[sp.Matrix([1 if i==k else 0 for i in range(4)]) for k in range(4)]
M=sp.Matrix.hstack((uu+dd)/r2, I*(uu-dd)/r2, I*(ud+du)/r2, (ud-du)/r2)
assert sp.simplify(M.H*M)==sp.eye(4)
tr=lambda X: sp.simplify(M.H*X*M)
A=[sp.simplify(tr(s)/I) for s in S1]; B=[sp.simplify(tr(s)/I) for s in S2]
ok=lambda b,msg: print(("PASS " if b else "FAIL ")+msg) or b
res=[]
res.append(ok(all(x.is_real for X in A+B for x in X) and all(X.T==-X for X in A+B),
   "1. S_a^alpha = i*(real antisymmetric) in the magic basis (6 matrices A_alpha, B_alpha)"))
res.append(ok(all(max(abs(e) for e in X.eigenvals())==h for X in A+B), "   ||A_alpha|| = ||B_alpha|| = 1/2"))
# leg bond: -S_a(j).S_a(j+1) = sum A x A
legS=sum((kron(S1[k],S1[k]) for k in range(3)),sp.zeros(16))
MM=kron(M,M)
res.append(ok(sp.simplify(-MM.H*legS*MM - sum((kron(A[k],A[k]) for k in range(3)),sp.zeros(16)))==sp.zeros(16),
   "2. -S_1(j).S_1(j+1) = sum_alpha A_alpha (x) A_alpha  (same matrix on both ends -> symmetric kernel)"))
legS2=sum((kron(S2[k],S2[k]) for k in range(3)),sp.zeros(16))
res.append(ok(sp.simplify(-MM.H*legS2*MM - sum((kron(B[k],B[k]) for k in range(3)),sp.zeros(16)))==sp.zeros(16),
   "   -S_2(j).S_2(j+1) = sum_alpha B_alpha (x) B_alpha"))
hr=tr(sum((S1[k]*S2[k] for k in range(3)),sp.zeros(4)))
res.append(ok(all(x.is_real for x in hr) and hr.T==hr, "3. rung term S1.S2 is real symmetric in the magic basis: diag "+str(list(hr.diagonal()))))
# signed permutation rotations: g in SO(3) proper signed permutations (24 elements)
def su2(Rm):
    # build SU(2) element for rotation matrix Rm (via axis-angle); use exponential of generators
    import sympy as s
    ang=s.acos((Rm.trace()-1)/2)
    if ang==0: return sp.eye(2)
    if ang==s.pi:
        # axis = eigenvector of Rm with eigenvalue 1
        v=(Rm+sp.eye(3)).columnspace()[0]; n=v/sp.sqrt(v.dot(v))
    else:
        n=sp.Matrix([Rm[2,1]-Rm[1,2],Rm[0,2]-Rm[2,0],Rm[1,0]-Rm[0,1]])/(2*s.sin(ang))
    gen=n[0]*sx+n[1]*sy+n[2]*sz
    return sp.simplify(sp.cos(ang/2)*sp.eye(2)-2*I*sp.sin(ang/2)*gen)
group=[]
for perm in itertools.permutations(range(3)):
    for signs in itertools.product((1,-1),repeat=3):
        Rm=sp.zeros(3)
        for i,p in enumerate(perm): Rm[p,i]=signs[i]
        if Rm.det()==1: group.append(Rm)
assert len(group)==24
allok=True; realok=True; hrok=True
for Rm in group:
    U=su2(Rm); Rg=sp.simplify(M.H*kron(U,U)*M)
    realok&=all(sp.simplify(sp.im(x))==0 for x in Rg) and sp.simplify(Rg.T*Rg)==sp.eye(4)
    hrok&=sp.simplify(Rg*hr*Rg.T-hr)==sp.zeros(4)
    for alpha in range(3):
        # g e_alpha = eps e_sigma
        col=Rm[:,alpha]; sig=[i for i in range(3) if col[i]!=0][0]; eps=col[sig]
        for X in (A,B):
            allok&=sp.simplify(Rg*X[alpha]*Rg.T - eps*X[sig])==sp.zeros(4)
res.append(ok(realok,"4. every g in the 24-element signed-permutation group acts on a rung by a REAL orthogonal R_g (U(x)U in magic basis)"))
res.append(ok(hrok,"   R_g commutes with the rung term"))
res.append(ok(allok,"5. rotation covariance R_g X_alpha R_g^T = eps_g(alpha) X_sigma_g(alpha) for X = A and X = B"))
print("ALL PASS" if all(res) else "SOME FAILED")
