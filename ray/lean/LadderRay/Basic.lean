/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import CertifiedGaps.Seed.LiftedSeed
import CertifiedGaps.ChainCheck

/-!
# Data types of the ray certificate
-/

namespace CertifiedGaps.HeisenbergLadder.Ray

open CertifiedGaps

/-- The two parametrizations: `J` form `H_leg + x H_rung`, `ε` form `H_rung + x H_leg`. -/
inductive Mode
  | J
  | eps
  deriving DecidableEq, Repr

/-- A table entry at a length `n ∈ {4, 6, 8}` (rows `n = 4, 6, 8`, columns the twists). -/
def tableAt (rows : List (List ℚ)) (g : Fin 3) (n : ℕ) : Option ℚ :=
  if n ∈ [4, 6, 8] then some ((rows.getD ((n - 4) / 2) []).getD g 0) else none

/-- The table with the given lower and upper rows. -/
def tableOf (lo hi : List (List ℚ)) : TraceBounds 2 where
  lengths := [4, 6, 8]
  lo := tableAt lo
  hi := tableAt hi

/-- One interval of the certificate. -/
structure RayInterval where
  mode : Mode
  xm : ℚ
  x0 : ℚ
  x1 : ℚ
  xp : ℚ
  b : ℚ
  a0 : ℚ
  a1 : ℚ
  eLeg : ℚ
  eRung : ℚ
  seed : LiftedSeed
  chain : ChainCertificate
  gap : ℚ

/-- One grid enclosure `lo ≤ log Tr e^{-b H_n(g; x)} ≤ hi`. -/
structure GridEntry where
  mode : Mode
  x : ℚ
  b : ℚ
  n : ℕ
  g : Fin 3
  lo : ℚ
  hi : ℚ

end CertifiedGaps.HeisenbergLadder.Ray
