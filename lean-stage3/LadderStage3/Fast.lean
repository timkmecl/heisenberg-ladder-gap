/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.Packed
import PackedEval

/-!
# The packed totals with the precompiled evaluator

`PackedEval` is a Mathlib-free copy of the packed recursion (`runCols`, `numerator`,
`numeratorE` and their helpers), precompiled to native code. Every copy is proved equal to its
original here (`packedTotalF_eq`, `packedTotalEF_eq`). `FastRep.lean` adds the representative and
assembles `packedTotalLF`; evaluating it with `native_decide` runs the hot loops natively.
-/

namespace CertifiedGaps.HeisenbergLadder.Stage3

open CertifiedGaps.Trace.Packed CertifiedGaps.SpinOneHeisenberg.ThermalPacked

/-- The copies of the band data. -/
def cvH (h : Hop) : PackedEval.Hop := ⟨h.up, h.off, h.mask⟩
def cvB (D : Band) : PackedEval.Band := ⟨D.pos, D.neg, D.hops.map cvH, D.phops.map cvH⟩
def cvP (P : Params) : PackedEval.Params := ⟨P.w, P.b, P.s, P.S, P.M⟩

theorem axpy_eq : ∀ a m y : List ℕ, CertifiedGaps.Trace.Packed.axpy a m y = PackedEval.axpy a m y
  | a :: as, m :: ms, y :: ys => by
    simp only [CertifiedGaps.Trace.Packed.axpy, PackedEval.axpy, axpy_eq as ms ys]
  | [], _, _ => by simp [CertifiedGaps.Trace.Packed.axpy, PackedEval.axpy]
  | _ :: _, [], _ => by simp [CertifiedGaps.Trace.Packed.axpy, PackedEval.axpy]
  | _ :: _, _ :: _, [] => by simp [CertifiedGaps.Trace.Packed.axpy, PackedEval.axpy]

theorem mulList_eq : ∀ m y : List ℕ, CertifiedGaps.Trace.Packed.mulList m y = PackedEval.mulList m y
  | m :: ms, y :: ys => by
    simp only [CertifiedGaps.Trace.Packed.mulList, PackedEval.mulList, mulList_eq ms ys]
  | [], _ => by simp [CertifiedGaps.Trace.Packed.mulList, PackedEval.mulList]
  | _ :: _, [] => by simp [CertifiedGaps.Trace.Packed.mulList, PackedEval.mulList]

theorem shift_eq (h : Hop) (ys : List ℕ) : h.shift ys = (cvH h).shift ys := rfl

theorem negAcc_eq (D : Band) (ys : List ℕ) :
    CertifiedGaps.Trace.Packed.negAcc D ys = PackedEval.negAcc (cvB D) ys := by
  simp only [CertifiedGaps.Trace.Packed.negAcc, PackedEval.negAcc, cvB, List.foldl_map,
    mulList_eq, axpy_eq, shift_eq]
  rfl

theorem posAcc_eq (D : Band) (ys : List ℕ) :
    CertifiedGaps.Trace.Packed.posAcc D ys = PackedEval.posAcc (cvB D) ys := by
  simp only [CertifiedGaps.Trace.Packed.posAcc, PackedEval.posAcc, cvB, List.foldl_map,
    mulList_eq, axpy_eq, shift_eq]
  rfl

theorem rowVal_eq (P : Params) (LM tk a c b : ℕ) :
    CertifiedGaps.Trace.Packed.rowVal P LM tk a c b = PackedEval.rowVal (cvP P) LM tk a c b := rfl

theorem finish_eq (P : Params) (LM HM T hR t : ℕ) : ∀ e c a b : List ℕ,
    CertifiedGaps.Trace.Packed.finish P LM HM T hR t e c a b =
      PackedEval.finish (cvP P) LM HM T hR t e c a b
  | e :: es, c :: cs, a :: as, b :: bs => by
    simp only [CertifiedGaps.Trace.Packed.finish, PackedEval.finish, rowVal_eq,
      finish_eq P LM HM T hR t es cs as bs]
  | [], _, _, _ => by simp [CertifiedGaps.Trace.Packed.finish, PackedEval.finish]
  | _ :: _, [], _, _ => by simp [CertifiedGaps.Trace.Packed.finish, PackedEval.finish]
  | _ :: _, _ :: _, [], _ => by simp [CertifiedGaps.Trace.Packed.finish, PackedEval.finish]
  | _ :: _, _ :: _, _ :: _, [] => by simp [CertifiedGaps.Trace.Packed.finish, PackedEval.finish]

theorem step_eq (P : Params) (D : Band) (cstP E : List ℕ) (LM HM T hR t : ℕ) :
    CertifiedGaps.Trace.Packed.step P D cstP E LM HM T hR t =
      PackedEval.step (cvP P) (cvB D) cstP E LM HM T hR t := by
  funext ys
  simp only [CertifiedGaps.Trace.Packed.step, PackedEval.step, finish_eq, posAcc_eq, negAcc_eq]

theorem repunit_eq : CertifiedGaps.Trace.Packed.repunit = PackedEval.repunit := rfl

theorem runCols_eq (P : Params) (D : Band) (cst : List ℕ) (d : ℕ) (E : List ℕ) (nc : ℕ)
    (cs : List ℕ) :
    CertifiedGaps.Trace.Packed.runCols P D cst d E nc cs =
      PackedEval.runCols (cvP P) (cvB D) cst d E nc cs := by
  simp only [CertifiedGaps.Trace.Packed.runCols, PackedEval.runCols, step_eq, repunit_eq]
  rfl

theorem laneSq_eq' (P : Params) : ∀ (y : ℕ) (v : List ℕ),
    CertifiedGaps.Trace.Packed.laneSq P y v = PackedEval.laneSq (cvP P) y v
  | y, vr :: vs => by
    simp only [CertifiedGaps.Trace.Packed.laneSq, PackedEval.laneSq, laneSq_eq' P (y >>> P.w) vs]
    rfl
  | _, [] => by simp [CertifiedGaps.Trace.Packed.laneSq, PackedEval.laneSq]

theorem numerator_eq (P : Params) (u v ys : List ℕ) :
    CertifiedGaps.Trace.Packed.numerator P u v ys = PackedEval.numerator (cvP P) u v ys := by
  simp only [CertifiedGaps.Trace.Packed.numerator, PackedEval.numerator, laneSq_eq']

theorem laneNormSq_eq' (P : Params) : ∀ (y y' : ℕ) (v : List ℕ),
    CertifiedGaps.Trace.Packed.laneNormSq P y y' v = PackedEval.laneNormSq (cvP P) y y' v
  | y, y', vr :: vs => by
    simp only [CertifiedGaps.Trace.Packed.laneNormSq, PackedEval.laneNormSq,
      laneNormSq_eq' P (y >>> P.w) (y' >>> P.w) vs]
    rfl
  | _, _, [] => by simp [CertifiedGaps.Trace.Packed.laneNormSq, PackedEval.laneNormSq]

theorem numeratorE_eq (P : Params) (d : ℕ) (v ys : List ℕ) :
    CertifiedGaps.Trace.Packed.numeratorE P d v ys = PackedEval.numeratorE (cvP P) d v ys := by
  simp only [CertifiedGaps.Trace.Packed.numeratorE, PackedEval.numeratorE, laneNormSq_eq']

/-! ### The packed totals with the copies -/

/-- `packedTotal` with the copied recursion. -/
def packedTotalF (P : Params) (D : Band) (f : ℕ → ℕ) (d : ℕ) (cs : List ℕ) : Option ℕ :=
  let cst := D.cst P d
  if D.check P cst d then
    let cnt := countArr d f
    let cols := repCols cnt d
    (PackedEval.runCols (cvP P) (cvB D) cst d (colUnits P.w cols d) cols.length cs).map fun ys ↦
      PackedEval.numerator (cvP P) (List.replicate d 1) (cols.map (cnt.getD · 0)) ys
  else none

/-- `packedTotalE` with the copied recursion. -/
def packedTotalEF (P : Params) (D : Band) (f : ℕ → ℕ) (d : ℕ) (cs : List ℕ) : Option ℤ :=
  let cst := D.cst P (d + d)
  if D.check P cst (d + d) then
    let cnt := countArr d f
    let cols := repCols cnt d
    (PackedEval.runCols (cvP P) (cvB D) cst (d + d) (colUnits P.w cols (d + d)) cols.length
      cs).map fun ys ↦ PackedEval.numeratorE (cvP P) d (cols.map (cnt.getD · 0)) ys
  else none

theorem packedTotalF_eq (P : Params) (D : Band) (f : ℕ → ℕ) (d : ℕ) (cs : List ℕ) :
    packedTotalF P D f d cs = packedTotal P D f d cs := by
  simp only [packedTotalF, packedTotal, runCols_eq, numerator_eq]

theorem packedTotalEF_eq (P : Params) (D : Band) (f : ℕ → ℕ) (d : ℕ) (cs : List ℕ) :
    packedTotalEF P D f d cs = packedTotalE P D f d cs := by
  simp only [packedTotalEF, packedTotalE, runCols_eq, numeratorE_eq]

end CertifiedGaps.HeisenbergLadder.Stage3
