/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import CertifiedGaps.Models.HeisenbergLadderMagic
import CertifiedGaps.Transfer.SingleSiteA4

/-!
# `A₄` sectors of the two-leg ladder

In the magic basis (`HeisenbergLadderMagic`) the spin rotations act on a rung by real signed
permutations, and the bond factors `X_{a,α}` transform as the components of a vector:

* the `π` rotations about `x` and `y` are the diagonal sign matrices `diag(1, -1, 1, -1)` and
  `diag(1, -1, -1, 1)`, with `R X_{a,α} R = r_α X_{a,α}` for the axis signs
  `r^x = (1, -1, -1)`, `r^y = (-1, 1, -1)`;
* the cyclic relabeling `x → y → z → x` of the axes is the permutation `(e₁ e₂ e₃)` of the
  magic basis (fixing the singlet `e₄`): `X_{a,α+1}(i, j) = X_{a,α}(σ i, σ j)`;
* the rung term `diag(1/4, 1/4, 1/4, -3/4)` is invariant under all of them.

So the generic `A₄` theorem applies (`ladderA4`), and the plain, `P`-twisted and `C`-twisted
traces of the magic ladder have the sector form `SectorScheme.ion` (`sectorApprox_ion`).
The integer identities behind each symmetry are checked by `decide`.
-/

open Matrix

namespace CertifiedGaps.HeisenbergLadder.Magic

open SingleSite

/-! ### Integer data -/

/-- An entry of an integer `4 × 4` matrix (a plain function value, so that statements about
entries are decidable). -/
def ent (M : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 4) : ℤ := M i j

/-- The rung term as a plain function. -/
def O4f (i j : Fin 4) : ℤ := if i = j then ![1, 1, 1, -3] i else 0

theorem O4_eq (i j : Fin 4) : O4 i j = O4f i j := by
  simp [O4, O4f, diagonal_apply]

/-- The axis signs of the `π` rotation about `x`. -/
def rxi : Fin 3 → ℤ := ![1, -1, -1]
/-- The axis signs of the `π` rotation about `y`. -/
def ryi : Fin 3 → ℤ := ![-1, 1, -1]
/-- The `π` rotation about `x` on the magic basis. -/
def dxi : Fin 4 → ℤ := ![1, -1, 1, -1]
/-- The `π` rotation about `y` on the magic basis. -/
def dyi : Fin 4 → ℤ := ![1, -1, -1, 1]

theorem X2_sign_x : ∀ α i j, dxi i * dxi j * X2 α i j = rxi α.2 * X2 α i j := by decide
theorem X2_sign_y : ∀ α i j, dyi i * dyi j * X2 α i j = ryi α.2 * X2 α i j := by decide
theorem O4f_sign_x : ∀ i j, dxi i * dxi j * O4f i j = O4f i j := by decide
theorem O4f_sign_y : ∀ i j, dyi i * dyi j * O4f i j = O4f i j := by decide
theorem O4_sign_x (i j : Fin 4) : dxi i * dxi j * O4 i j = O4 i j := by
  rw [O4_eq]; exact O4f_sign_x i j
theorem O4_sign_y (i j : Fin 4) : dyi i * dyi j * O4 i j = O4 i j := by
  rw [O4_eq]; exact O4f_sign_y i j
theorem dxi_sq : ∀ i, dxi i * dxi i = 1 := by decide
theorem dyi_sq : ∀ i, dyi i * dyi i = 1 := by decide

/-- The cyclic relabeling of the axes on the magic basis as a function: `σ = (0 1 2)`, `3` fixed,
read as `X_{a,α+1}(i, j) = X_{a,α}(σ i, σ j)`. -/
def cpermF : Fin 4 → Fin 4 := ![1, 2, 0, 3]

/-- The next axis `x → y → z → x`. -/
def nextAxis : Fin 3 → Fin 3 := ![1, 2, 0]

theorem finRotate_three (k : Fin 3) : finRotate 3 k = nextAxis k := by
  fin_cases k <;> rfl

/-- `σ` as a permutation. -/
def cperm : Equiv.Perm (Fin 4) where
  toFun := cpermF
  invFun := ![2, 0, 1, 3]
  left_inv := by decide
  right_inv := by decide

theorem X2tab_cycle : ∀ (a : Fin 2) (k : Fin 3) (i j : Fin 4),
    ent (X2tab a (nextAxis k)) i j = ent (X2tab a k) (cpermF i) (cpermF j) := by decide

theorem X2_cycle (α : Fin 2 × Fin 3) (i j : Fin 4) :
    X2 (α.1, finRotate 3 α.2) i j = X2 α (cperm i) (cperm j) := by
  obtain ⟨a, k⟩ := α
  rw [X2, finRotate_three]
  exact X2tab_cycle a k i j

theorem O4f_cycle : ∀ i j, O4f (cpermF i) (cpermF j) = O4f i j := by decide

theorem O4_cycle (i j : Fin 4) : O4 (cperm i) (cperm j) = O4 i j := by
  rw [O4_eq, O4_eq]; exact O4f_cycle i j

/-! ### The symmetries -/

/-- A sign vector on the rung space from one on `Fin 4`. -/
def rungSign (d : Fin 4 → ℤ) : Fin 2 × Fin 2 → ℝ := fun p ↦ (d (finProdFinEquiv p) : ℝ)

theorem rungSign_sq {d : Fin 4 → ℤ} (hd : ∀ i, d i * d i = 1) (p : Fin 2 × Fin 2) :
    rungSign d p * rungSign d p = 1 := by
  simp only [rungSign]; exact_mod_cast hd _

/-- A `π` rotation about an axis, as a sign symmetry of the magic ladder. -/
noncomputable def axisSym (Jperp : ℝ) (d : Fin 4 → ℤ) (r : Fin 3 → ℤ) (hd : ∀ i, d i * d i = 1)
    (hr : ∀ k, r k * r k = 1) (hX : ∀ α i j, d i * d j * X2 α i j = r α.2 * X2 α i j)
    (hO : ∀ i j, d i * d j * O4 i j = O4 i j) :
    SignSymmetry (magic Jperp).C (magic Jperp).o where
  sign α := (r α.2 : ℝ)
  sign_sq α := by exact_mod_cast hr α.2
  map := conjAlgHom (signUnitary (rungSign d) (rungSign_sq hd))
  trace_map := trace_conjAlgHom _
  map_C α := by
    rw [conjAlgHom_signUnitary_apply]
    ext p q
    have h : (d (finProdFinEquiv p) : ℝ) * d (finProdFinEquiv q) *
        X2 α (finProdFinEquiv p) (finProdFinEquiv q) =
          r α.2 * X2 α (finProdFinEquiv p) (finProdFinEquiv q) := by
      exact_mod_cast hX α _ _
    simp only [of_apply, magic, X, rung, submatrix_apply, map_apply, Matrix.smul_apply,
      smul_eq_mul, rungSign]
    linear_combination h / 2
  map_o := by
    rw [conjAlgHom_signUnitary_apply]
    ext p q
    have h : (d (finProdFinEquiv p) : ℝ) * d (finProdFinEquiv q) *
        O4 (finProdFinEquiv p) (finProdFinEquiv q) = O4 (finProdFinEquiv p) (finProdFinEquiv q) := by
      exact_mod_cast hO _ _
    simp only [of_apply, magic, rungO, rung, submatrix_apply, map_apply, Matrix.smul_apply,
      smul_eq_mul, rungSign]
    linear_combination Jperp * h / 4

/-- The relabeling of the bond labels: `(a, α) ↦ (a, α + 1)`. -/
def labelCycle : Equiv.Perm (Fin 2 × Fin 3) := Equiv.prodCongr (Equiv.refl _) (finRotate 3)

/-- The basis permutation of the rung space for the cyclic relabeling. -/
def rungCycle : Equiv.Perm (Fin 2 × Fin 2) :=
  finProdFinEquiv.trans (cperm.trans (finProdFinEquiv (m := 2) (n := 2)).symm)

/-- The cyclic relabeling of the axes, as a label symmetry of the magic ladder. -/
noncomputable def cycleSym (Jperp : ℝ) : LabelSymmetry (magic Jperp).C (magic Jperp).o where
  perm := labelCycle
  map := (reindexAlgEquiv ℝ ℝ rungCycle.symm).toAlgHom
  trace_map A := trace_reindex_self _ A
  map_C α := by
    change reindexAlgEquiv ℝ ℝ rungCycle.symm (X α) = X (labelCycle α)
    ext p q
    simp only [coe_reindexAlgEquiv, reindex_apply, submatrix_apply, Equiv.symm_symm, X, rung,
      map_apply, rungCycle, labelCycle, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.prodCongr_apply, Equiv.coe_refl]
    rw [show Prod.map id (finRotate 3) α = (α.1, finRotate 3 α.2) from rfl, X2_cycle]
  map_o := by
    change reindexAlgEquiv ℝ ℝ rungCycle.symm (Jperp • rungO) = Jperp • rungO
    ext p q
    simp only [coe_reindexAlgEquiv, reindex_apply, submatrix_apply, Equiv.symm_symm, rungO, rung,
      map_apply, rungCycle, Equiv.trans_apply, Equiv.apply_symm_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [O4_cycle]

/-- **The `A₄` symmetry of the magic ladder.** -/
noncomputable def ladderA4 (Jperp : ℝ) : A4Symmetry (magic Jperp).C (magic Jperp).o where
  x := axisSym Jperp dxi rxi dxi_sq (by decide) X2_sign_x O4_sign_x
  y := axisSym Jperp dyi ryi dyi_sq (by decide) X2_sign_y O4_sign_y
  cycle := cycleSym Jperp
  x_cycle α := by
    obtain ⟨a, k⟩ := α
    fin_cases k <;> norm_num [axisSym, cycleSym, labelCycle, rxi, ryi]
  y_cycle α := by
    obtain ⟨a, k⟩ := α
    fin_cases k <;> norm_num [axisSym, cycleSym, labelCycle, rxi, ryi]
  cycle_cube α := by
    obtain ⟨a, k⟩ := α
    fin_cases k <;> rfl

/-- The `P` twist of the generic theorem: the signs `r^x r^y = (-1, -1, 1)` of the `π` rotation
about `z`. -/
theorem ladderA4_sz (Jperp : ℝ) (α : Fin 2 × Fin 3) :
    (ladderA4 Jperp).sz α = ![(-1 : ℝ), -1, 1] α.2 := by
  obtain ⟨a, k⟩ := α
  fin_cases k <;> norm_num [D2Symmetry.sz, ladderA4, axisSym, rxi, ryi]

/-- **Sector form of the magic ladder.** For `β ≥ 0` and finitely many lengths `n ≥ 2`, the
plain, `P`-twisted and cyclically twisted traces are approximated by `I + 2O + 3N`,
`I + 2O - N`, `I - O`. -/
theorem sectorApprox_ion (Jperp : ℝ) {β : ℝ} (hβ : 0 ≤ β) (ns : Finset ℕ)
    (hns : ∀ n ∈ ns, 2 ≤ n) :
    SectorApprox SectorScheme.ion
      ![fun n ↦ (magic Jperp).partitionFunction n β,
        fun n ↦ SingleSite.partitionFunction (magic Jperp).C (magic Jperp).o n
          (ladderA4 Jperp).sz β,
        fun n ↦ twistPartitionFunction (magic Jperp).C (magic Jperp).o n (fun _ ↦ 1)
          labelCycle β] ns :=
  (magic Jperp).sectorApprox_ion rfl (ladderA4 Jperp) hβ ns hns

end CertifiedGaps.HeisenbergLadder.Magic
