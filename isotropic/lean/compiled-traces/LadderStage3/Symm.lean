/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.Ints
import CertifiedGaps.Ring.SymmetryPhase
import CertifiedGaps.Trace.OrbitConj

/-!
# Column symmetries and representatives

The columns of `F = e^{-(b/2)(8 H_n(g) + c)}` have equal norms along the orbits of four
generators (`columnNorm_ladderGens`):

* the shift of the rungs with the gauge phase `z^{N↑}` (`N↑` the number of up spins) on rung `0`,
  a unitary symmetry: it moves the seam by one bond;
* the reversal of the rungs, which takes the twist phase `z` to `z̄`: antiunitary;
* the flip of all spins, which also takes `z` to `z̄`: antiunitary;
* the exchange of the two legs: unitary.

`ladderRep σ` is the state of least number among the images of `σ` under the `8n` products
`swap^s flip^f rev^r shift^k`; it lies in the orbit (`exists_closure_ladderRep`).
-/

open Matrix

namespace CertifiedGaps.HeisenbergLadder.Stage3

open CertifiedGaps.Trace CertifiedGaps.Trace.EisensteinInt CertifiedGaps.Spectral

/-! ### The bond identities, by `decide` -/

/-- The number of up spins of a rung. -/
def nUp (r : Rung) : ℕ := (if r.1 = 0 then 1 else 0) + (if r.2 = 0 then 1 else 0)

/-- The gauge phase `z^{N↑}` and its inverse `z̄^{N↑}`. -/
def gaugeP (g : Fin 3) (r : Rung) : EisensteinInt := twistPhase g ^ nUp r
def gaugeQ (g : Fin 3) (r : Rung) : EisensteinInt := conjHom (twistPhase g) ^ nUp r

/-- Two Eisenstein integers are equal if their coordinates are. -/
theorem eis_eq {z w : EisensteinInt} (h : z.u = w.u ∧ z.v = w.v) : z = w :=
  EisensteinInt.ext h.1 h.2

theorem gauge_mul' : ∀ (g : Fin 3) (r : Rung), (gaugeP g r * gaugeQ g r).u = (1 : EisensteinInt).u ∧
    (gaugeP g r * gaugeQ g r).v = (1 : EisensteinInt).v := by decide +kernel

theorem gauge_normSq : ∀ (g : Fin 3) (r : Rung), normSq (gaugeQ g r) = 1 := by decide +kernel

theorem gauge_right' : ∀ (g : Fin 3) (a b c e : Rung),
    (bondE (twistPhase g) (a, b) (c, e) * gaugeP g e).u = (gaugeP g b * bondE 1 (a, b) (c, e)).u ∧
    (bondE (twistPhase g) (a, b) (c, e) * gaugeP g e).v = (gaugeP g b * bondE 1 (a, b) (c, e)).v := by
  decide +kernel

theorem gauge_left' : ∀ (g : Fin 3) (a b c e : Rung),
    (bondE 1 (a, b) (c, e) * gaugeP g c).u = (gaugeP g a * bondE (twistPhase g) (a, b) (c, e)).u ∧
    (bondE 1 (a, b) (c, e) * gaugeP g c).v = (gaugeP g a * bondE (twistPhase g) (a, b) (c, e)).v := by
  decide +kernel

/-- Reversing the two rungs of a bond conjugates it. -/
theorem bond_swap' : ∀ (g : Fin 3) (p q : Rung × Rung),
    (conjHom (bondE (twistPhase g) p.swap q.swap)).u = (bondE (twistPhase g) p q).u ∧
    (conjHom (bondE (twistPhase g) p.swap q.swap)).v = (bondE (twistPhase g) p q).v := by
  decide +kernel

/-- The flip of all spins of a rung. -/
def flipRung : Equiv.Perm Rung := Equiv.prodCongr Fin.revPerm Fin.revPerm

/-- The exchange of the legs of a rung. -/
def swapRung : Equiv.Perm Rung := Equiv.prodComm (Fin 2) (Fin 2)

/-- Flipping all spins conjugates the bond. -/
theorem bond_flip' : ∀ (g : Fin 3) (p q : Rung × Rung),
    (conjHom (bondE (twistPhase g) (Prod.map flipRung flipRung p) (Prod.map flipRung flipRung q))).u =
      (bondE (twistPhase g) p q).u ∧
    (conjHom (bondE (twistPhase g) (Prod.map flipRung flipRung p) (Prod.map flipRung flipRung q))).v =
      (bondE (twistPhase g) p q).v := by
  decide +kernel

/-- Exchanging the legs leaves the bond unchanged. -/
theorem bond_legs' : ∀ (g : Fin 3) (p q : Rung × Rung),
    (bondE (twistPhase g) (Prod.map swapRung swapRung p) (Prod.map swapRung swapRung q)).u =
      (bondE (twistPhase g) p q).u ∧
    (bondE (twistPhase g) (Prod.map swapRung swapRung p) (Prod.map swapRung swapRung q)).v =
      (bondE (twistPhase g) p q).v := by
  decide +kernel

/-! ### The generators -/

/-- The four generators: shift, reversal, spin flip, leg exchange. -/
def ladderGens (n : ℕ) : Set (Equiv.Perm (Fin n → Rung)) :=
  {relabel (finRotate n), relabel Fin.revPerm, onsite flipRung, onsite swapRung}

theorem ringE_map_conj (n : ℕ) (g : Fin 3) :
    (ringE n g).map conjHom =
      twistedRingHamiltonian ((bondE 1).map conjHom) ((bondE (twistPhase g)).map conjHom) n :=
  twistedRingHamiltonian_map _ _ _ conjHom.toAddMonoidHom

/-- **The generators preserve the column norms** of `gibbsHalf (8 H_n(g)) b c`. -/
theorem columnNorm_ladderGens {n : ℕ} (hn : 2 ≤ n) (g : Fin 3) (b c : ℝ) :
    ∀ e ∈ ladderGens n, ∀ r, nsq (gibbsHalf ((ringE n g).map toComplex) b c *ᵥ Pi.single (e r) 1) =
      nsq (gibbsHalf ((ringE n g).map toComplex) b c *ᵥ Pi.single r 1) := by
  have hconj : ∀ z, toComplex (conjHom z) = star (toComplex z) := toComplex_conj
  have hone : ∀ σ : Fin n → Rung, ‖toComplex ((fun _ ↦ (1 : EisensteinInt)) σ)‖ = 1 :=
    fun _ ↦ by simp
  have hH : ((ringE n g).map toComplex).IsHermitian := by
    rw [ringE_map hn]; exact (Magic.physicalTwisted_isHermitian 1 _ n).smul (by simp)
  intro e he r
  rcases he with rfl | rfl | rfl | rfl
  · -- The shift with the gauge phase at rung `0`.
    have hi := intertwines_twisted_rotate_of_inv hn (gaugeP g) (gaugeQ g)
      (fun a ↦ eis_eq (gauge_mul' g a)) (B := bondE 1) (Bc := bondE (twistPhase g))
      (fun a b c e ↦ eis_eq (gauge_right' g a b c e)) (fun a b c e ↦ eis_eq (gauge_left' g a b c e))
    exact (IsColumnSymmetry.of_map toComplex
      (fun σ ↦ by
        rw [one_mul]
        have h2 := norm_toComplex_sq (gaugeQ g (σ ⟨0, by omega⟩))
        rw [gauge_normSq, Int.cast_one] at h2
        nlinarith [norm_nonneg (toComplex (gaugeQ g (σ ⟨0, by omega⟩)))]) hi).nsq_gibbsHalf b c r
  · -- The reversal, antiunitary.
    have hi := intertwines_twisted_reverse_swap (L := n) (by omega)
      (B := (bondE 1).map conjHom) (Bc := (bondE (twistPhase g)).map conjHom) (B₁ := bondE 1)
      (Bc₁ := bondE (twistPhase g))
      (Matrix.ext fun p q ↦ eis_eq (bond_swap' 0 p q))
      (Matrix.ext fun p q ↦ eis_eq (bond_swap' g p q))
    rw [← ringE_map_conj] at hi
    exact (IsConjColumnSymmetry.of_map toComplex conjHom hconj hone hi).nsq_gibbsHalf hH b c r
  · -- The spin flip, antiunitary.
    have hi := intertwines_twisted_onsite_map (L := n) flipRung
      (B := (bondE 1).map conjHom) (Bc := (bondE (twistPhase g)).map conjHom) (B₁ := bondE 1)
      (Bc₁ := bondE (twistPhase g))
      (Matrix.ext fun p q ↦ eis_eq (bond_flip' 0 p q))
      (Matrix.ext fun p q ↦ eis_eq (bond_flip' g p q))
    rw [← ringE_map_conj] at hi
    exact (IsConjColumnSymmetry.of_map toComplex conjHom hconj hone hi).nsq_gibbsHalf hH b c r
  · -- The leg exchange, unitary.
    have hi := intertwines_twisted_onsite_map (L := n) swapRung
      (B := bondE 1) (Bc := bondE (twistPhase g)) (B₁ := bondE 1) (Bc₁ := bondE (twistPhase g))
      (Matrix.ext fun p q ↦ eis_eq (bond_legs' 0 p q))
      (Matrix.ext fun p q ↦ eis_eq (bond_legs' g p q))
    exact (IsColumnSymmetry.of_map toComplex hone hi).nsq_gibbsHalf b c r

/-! ### Representatives -/

/-- The number of a rung: `(a, b) ↦ b + 2a`. -/
def rungNum : Rung ≃ Fin 4 := finProdFinEquiv

/-- The number of a state, rung `0` least significant: `∑ⱼ (b_j + 2a_j) 4ʲ`. -/
def stateNum (n : ℕ) : (Fin n → Rung) ≃ Fin (4 ^ n) :=
  (Equiv.arrowCongr (Equiv.refl _) rungNum).trans finFunctionFinEquiv

/-- The `8n` products `swap^s flip^f rev^r shift^k`. -/
def orbitPerms (n : ℕ) : List (Equiv.Perm (Fin n → Rung)) :=
  (List.range n).flatMap fun k ↦ [false, true].flatMap fun r ↦ [false, true].flatMap fun f ↦
    [false, true].map fun s ↦
      (if s then onsite swapRung else 1) * (if f then onsite flipRung else 1) *
        (if r then relabel Fin.revPerm else 1) * relabel (finRotate n) ^ k

/-- One step of the search for the least number. -/
def lexStep {n : ℕ} (a : ℕ × (Fin n → Rung)) (b : Fin n → Rung) : ℕ × (Fin n → Rung) :=
  if (stateNum n b : ℕ) < a.1 then (stateNum n b, b) else a

/-- **The representative**: the state of least number among the images of `σ`. -/
def ladderRep {n : ℕ} (σ : Fin n → Rung) : Fin n → Rung :=
  (((orbitPerms n).map (· σ)).foldl lexStep ((stateNum n σ : ℕ), σ)).2

theorem foldl_lexStep_mem {n : ℕ} (l : List (Fin n → Rung)) (a : ℕ × (Fin n → Rung)) :
    (l.foldl lexStep a).2 ∈ a.2 :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons]
    have h := ih (lexStep a b)
    unfold lexStep at h ⊢
    split_ifs at h ⊢ with hb
    · rcases List.mem_cons.1 h with h | h
      · rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem orbitPerms_mem_closure {n : ℕ} {p : Equiv.Perm (Fin n → Rung)} (hp : p ∈ orbitPerms n) :
    p ∈ Submonoid.closure (ladderGens n) := by
  have hg : ∀ e ∈ ladderGens n, e ∈ Submonoid.closure (ladderGens n) :=
    fun e he ↦ Submonoid.subset_closure he
  have h1 : relabel (finRotate n) ∈ Submonoid.closure (ladderGens n) := hg _ (by simp [ladderGens])
  have h2 : (relabel Fin.revPerm : Equiv.Perm (Fin n → Rung)) ∈ Submonoid.closure (ladderGens n) :=
    hg _ (by simp [ladderGens])
  have h3 : (onsite flipRung : Equiv.Perm (Fin n → Rung)) ∈ Submonoid.closure (ladderGens n) :=
    hg _ (by simp [ladderGens])
  have h4 : (onsite swapRung : Equiv.Perm (Fin n → Rung)) ∈ Submonoid.closure (ladderGens n) :=
    hg _ (by simp [ladderGens])
  simp only [orbitPerms, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false] at hp
  obtain ⟨k, -, r, -, f, -, s, -, rfl⟩ := hp
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ ?_) ?_)
    (Submonoid.pow_mem _ h1 k)
  · split_ifs; exacts [h4, Submonoid.one_mem _]
  · split_ifs; exacts [h3, Submonoid.one_mem _]
  · split_ifs; exacts [h2, Submonoid.one_mem _]

/-- Every representative is the image of its state under the generators. -/
theorem exists_closure_ladderRep {n : ℕ} (σ : Fin n → Rung) :
    ∃ p ∈ Submonoid.closure (ladderGens n), p σ = ladderRep σ := by
  have hmem := foldl_lexStep_mem ((orbitPerms n).map (· σ)) ((stateNum n σ : ℕ), σ)
  change ladderRep σ ∈ _ at hmem
  rcases List.mem_cons.1 hmem with h | h
  · exact ⟨1, Submonoid.one_mem _, h.symm⟩
  · obtain ⟨p, hp, hpσ⟩ := List.mem_map.1 h
    exact ⟨p, orbitPerms_mem_closure hp, hpσ⟩

end CertifiedGaps.HeisenbergLadder.Stage3
