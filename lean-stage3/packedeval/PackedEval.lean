/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/

/-!
# A Mathlib-free copy of the packed Horner evaluator

The computational definitions of CertifiedGaps' `Trace/PackedHorner.lean`,
`Trace/PackedLanes.lean` and `Trace/PackedRealify.lean` used by a packed run, copied verbatim
into a package without Mathlib, so that they can be precompiled to native code. Each copy is
proved equal to its original in `LadderStage3/Fast.lean`. At the end, `repNumF` computes the
orbit representative on state numbers by digit arithmetic; `LadderStage3/FastRep.lean` proves it
equal to `repNum`. Nothing here needs to be read.
-/

namespace PackedEval

structure Hop where
  up : Bool
  off : Nat
  mask : List Nat

structure Band where
  pos : List Nat
  neg : List Nat
  hops : List Hop
  phops : List Hop := []

def axpy : List Nat → List Nat → List Nat → List Nat
  | a :: as, m :: ms, y :: ys => (a + m * y) :: axpy as ms ys
  | _, _, _ => []

def mulList : List Nat → List Nat → List Nat
  | m :: ms, y :: ys => (m * y) :: mulList ms ys
  | _, _ => []

def Hop.shift (h : Hop) (ys : List Nat) : List Nat :=
  if h.up then ys.drop h.off ++ List.replicate h.off 0 else List.replicate h.off 0 ++ ys

def negAcc (D : Band) (ys : List Nat) : List Nat :=
  D.hops.foldl (fun acc h => axpy acc h.mask (h.shift ys)) (mulList D.neg ys)

def posAcc (D : Band) (ys : List Nat) : List Nat :=
  D.phops.foldl (fun acc h => axpy acc h.mask (h.shift ys)) (mulList D.pos ys)

structure Params where
  w : Nat
  b : Nat
  s : Nat
  S : Nat
  M : Nat

def Params.B (P : Params) : Nat := 2 ^ P.b
def Params.half (P : Params) : Nat := 2 ^ (P.b - 1)

def repunit (w d : Nat) : Nat := (2 ^ (w * d) - 1) / (2 ^ w - 1)

def rowVal (P : Params) (LM tk a c b : Nat) : Nat :=
  ((((a + c - b) * P.M) >>> P.S) &&& LM) + tk

def finish (P : Params) (LM HM T hR t : Nat) :
    List Nat → List Nat → List Nat → List Nat → Option (List Nat)
  | e :: es, c :: cs, a :: as, b :: bs =>
    if (rowVal P LM (t * e) a c b + hR) &&& HM = T then
      (finish P LM HM T hR t es cs as bs).map (rowVal P LM (t * e) a c b :: ·)
    else none
  | _, _, _, _ => some []

def step (P : Params) (D : Band) (cstP E : List Nat) (LM HM T hR t : Nat) (ys : List Nat) :
    Option (List Nat) :=
  finish P LM HM T hR t E cstP (posAcc D ys) (negAcc D ys)

def runCols (P : Params) (D : Band) (cst : List Nat) (d : Nat) (E : List Nat) (nc : Nat)
    (cs : List Nat) : Option (List Nat) :=
  cs.foldr (fun t oy => oy.bind (step P D (cst.map (· * repunit P.w nc)) E
    ((2 ^ (P.w - P.S) - 1) * repunit P.w nc) ((2 ^ P.w - 2 ^ P.b) * repunit P.w nc)
    (2 ^ P.b * repunit P.w nc) (P.half * repunit P.w nc) t))
    (some (List.replicate d (P.B * repunit P.w nc)))

def laneSq (P : Params) : Nat → List Nat → Nat
  | y, vr :: vs => vr * ((((y % 2 ^ P.w : Nat) : Int) - P.B).natAbs ^ 2) + laneSq P (y >>> P.w) vs
  | _, [] => 0

def numerator (P : Params) (u v ys : List Nat) : Nat :=
  (List.zipWith (fun uk y => uk * laneSq P y v) u ys).sum

/-- `a² - ab + b²`, the norm `|a + bω|²`. -/
def normSqZ (a b : Int) : Int := a ^ 2 - a * b + b ^ 2

def laneNormSq (P : Params) : Nat → Nat → List Nat → Int
  | y, y', vr :: vs => vr * normSqZ (((y % 2 ^ P.w : Nat) : Int) - P.B)
      (((y' % 2 ^ P.w : Nat) : Int) - P.B) + laneNormSq P (y >>> P.w) (y' >>> P.w) vs
  | _, _, [] => 0

def numeratorE (P : Params) (d : Nat) (v ys : List Nat) : Int :=
  (List.zipWith (fun y y' => laneNormSq P y y' v) (ys.take d) (ys.drop d)).sum

end PackedEval

namespace PackedEval

/-- Digit `j` of `x` in base `4`. -/
def dig4 (x j : Nat) : Nat := x / 4 ^ j % 4

/-- The number with digits `d 0, …, d (n-1)` in base `4`. -/
def numOf (n : Nat) (d : Nat → Nat) : Nat := ((List.range n).map fun i => d i * 4 ^ i).sum

/-- The rung code after the spin flip and the leg exchange: `c ↦ 3 - c`, `b + 2a ↦ a + 2b`. -/
def trCode (f s : Bool) (c : Nat) : Nat :=
  let c1 := if f then 3 - c else c
  if s then c1 / 2 + 2 * (c1 % 2) else c1

/-- The site read by the reversal `r` and the shift by `k`. -/
def idxOf (n k : Nat) (r : Bool) (i : Nat) : Nat := ((if r then n - 1 - i else i) + k) % n

/-- The numbers of the images of `x` under `swap^s flip^f rev^r shift^k`, in the order of
`orbitPerms`. -/
def orbitNums (n x : Nat) : List Nat :=
  (List.range n).flatMap fun k => [false, true].flatMap fun r => [false, true].flatMap fun f =>
    [false, true].map fun s => numOf n fun i => trCode f s (dig4 x (idxOf n k r i))

/-- The least number in the orbit (the first one on ties). -/
def minStep (a b : Nat) : Nat := if b < a then b else a

/-- **The representative on numbers.** -/
def repNumF (n x : Nat) : Nat := if x < 4 ^ n then (orbitNums n x).foldl minStep x else 0

end PackedEval
