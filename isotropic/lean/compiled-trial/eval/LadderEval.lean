/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderEval.Data

/-!
# An array evaluator for the trial inequality (core Lean, no Mathlib)

Computes `Tr (T³⁰ O)` and `Tr T³²` of `HeisenbergLadderTrial.lean` (CertifiedGaps) with row-major
`Array Int` matrices, so that compiled code can decide `TrialInequality`. Nothing here is trusted:
`LadderCompiled.lean` proves that these arrays are the matrices of the Lean definitions. The
package has no dependencies, so it can be precompiled to native code cheaply.
-/

namespace LadderEval

/-- Entry `(i, j)` of an `n × n` row-major array. -/
def get (n : Nat) (a : Array Int) (i j : Nat) : Int := a.getD (i * n + j) 0

/-- The `n × n` array with entries `f i j`. -/
def ofFun (n : Nat) (f : Nat → Nat → Int) : Array Int :=
  Array.ofFn (n := n * n) fun k => f (k.val / n) (k.val % n)

/-- `acc + ∑_{l < k} f l`, as a loop. -/
def sumTo (f : Nat → Int) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc => sumTo f k (acc + f k)

def transpose (n : Nat) (a : Array Int) : Array Int := ofFun n fun i j => get n a j i

/-- Matrix product, reading the transposed second factor row by row. -/
def mul (n : Nat) (a b : Array Int) : Array Int :=
  let bt := transpose n b
  ofFun n fun i j => sumTo (fun l => get n a i l * get n bt j l) n 0

/-- `Tr (a b)`. -/
def traceMul (n : Nat) (a b : Array Int) : Int :=
  sumTo (fun i => sumTo (fun j => get n a i j * get n b j i) n 0) n 0

/-- The trial tensor `A` or `B` for rung code `s` (`= 2 leg0 + leg1`). -/
def tensorArr (raw : Array Nat) (s : Nat) : Array Int :=
  ofFun 32 fun a b => ((raw.getD (128 * a + 32 * s + b) 0 : Nat) : Int) - 8192

/-- Cell tensors `A (k / 4) * B (k % 4)`, `k < 16`. -/
def cells : Array (Array Int) :=
  Array.ofFn (n := 16) fun k => mul 32 (tensorArr rawA (k.val / 4)) (tensorArr rawB (k.val % 4))

def cell (k : Nat) : Array Int := cells.getD k #[]

/-- Pair products `Z_P = cell (P / 16) * cell (P % 16)`, `P < 256`. -/
def pairs : Array (Array Int) :=
  Array.ofFn (n := 256) fun p => mul 32 (cell (p.val / 16)) (cell (p.val % 16))

def pair (p : Nat) : Array Int := pairs.getD p #[]

/-! The integer bond on codes: rung `s = 2 leg0 + leg1`, cell `c = 4 s₁ + s₂`, pair `P = 16 c₁ + c₂`. -/
def sgN (x : Nat) : Int := if x = 0 then 1 else -1
/-- `exI` on two-spin codes `p = 2 x + y`. -/
def exN (p q : Nat) : Int :=
  if p = q then sgN (p / 2) * sgN (p % 2) else if q = 2 * (p % 2) + p / 2 then 2 else 0
def kdN (x y : Nat) : Int := if x = y then 1 else 0
/-- `legI` on rung codes. -/
def legN (r s t u : Nat) : Int :=
  exN (2 * (r / 2) + s / 2) (2 * (t / 2) + u / 2) * (kdN (r % 2) (t % 2) * kdN (s % 2) (u % 2)) +
    kdN (r / 2) (t / 2) * kdN (s / 2) (u / 2) * exN (2 * (r % 2) + s % 2) (2 * (t % 2) + u % 2)
/-- `cellI` on cell codes. -/
def cellN (c e : Nat) : Int :=
  legN (c / 4) (c % 4) (e / 4) (e % 4) + exN (c / 4) (e / 4) * kdN (c % 4) (e % 4) +
    kdN (c / 4) (e / 4) * exN (c % 4) (e % 4)
/-- `bondI` on pair codes. -/
def bondN (P Q : Nat) : Int :=
  cellN (P / 16) (Q / 16) * kdN (P % 16) (Q % 16) +
    kdN (P / 16 / 4) (Q / 16 / 4) * kdN (P % 16 % 4) (Q % 16 % 4) *
      legN (P / 16 % 4) (P % 16 / 4) (Q / 16 % 4) (Q % 16 / 4)

/-- The transfer matrix `T = ∑_c A'_c ⊗ A'_c` (`1024 × 1024`). -/
def transferArr : Array Int :=
  ofFun 1024 fun i j =>
    sumTo (fun k => get 32 (cell k) (i / 32) (j / 32) * get 32 (cell k) (i % 32) (j % 32)) 16 0

/-- `w_Q = ∑_P bond(P, Q) Z_P` (`256` arrays `32 × 32`). -/
def wArr : Array (Array Int) :=
  Array.ofFn (n := 256) fun q =>
    ofFun 32 fun a b => sumTo (fun p => bondN p q.val * get 32 (pair p) a b) 256 0

/-- The insertion `O = ∑_{P,Q} bond(P, Q) Z_P ⊗ Z_Q = ∑_Q w_Q ⊗ Z_Q`. -/
def insertionArr : Array Int :=
  ofFun 1024 fun i j =>
    sumTo (fun q => get 32 (wArr.getD q #[]) (i / 32) (j / 32) * get 32 (pair q) (i % 32) (j % 32))
      256 0

/-- `(T³⁰, T²)` by repeated squaring. -/
def powers (T : Array Int) : Array Int × Array Int :=
  let T2 := mul 1024 T T
  let T4 := mul 1024 T2 T2
  let T8 := mul 1024 T4 T4
  let T16 := mul 1024 T8 T8
  (mul 1024 (mul 1024 (mul 1024 T16 T8) T4) T2, T2)

/-- `(Tr (T³⁰ O), Tr T³²)`. -/
def traces : Int × Int :=
  let P := powers transferArr
  (traceMul 1024 P.1 insertionArr, traceMul 1024 P.1 P.2)

/-- The trial inequality as a Boolean. -/
def checkOf (p : Int × Int) : Bool := 100000 * p.1 < -924856 * p.2

def check : Bool := checkOf traces

end LadderEval
