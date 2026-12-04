import Mathlib

/-!
# An approximation algorithm for the orthogonal block minimization problem

Source: https://mathoverflow.net/questions/412564/minimizing-quadratic-objective-under-orthogonality-constraints
Credit: @kent234535

This formalizes the explicit request for an approximation algorithm with a
guarantee. The finite row index of the input matrix is the block index paired
with the index within the block. The objective is the square of the Frobenius
norm of the actual matrix product. The bound compares the algorithm to every
feasible competitor using the sum of the squared norms of the input blocks as
the reference value. The procedure uses exact arithmetic and comparisons.
-/

namespace OMA.S_mo_412564

open Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

abbrev Input (n d m : ℕ) := Matrix (Fin n × Fin d) (Fin m) ℝ
abbrev Rotation (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev Residual (d m : ℕ) := Matrix (Fin d) (Fin m) ℝ
abbrev Pair (n d : ℕ) := (Fin n × Fin n) × (Fin d × Fin d)

variable {n d m : ℕ}

def block (A : Input n d m) (i : Fin n) : Residual d m :=
  fun k t => A (i, k) t

def concatenate (R : Fin n → Rotation d) : Matrix (Fin d) (Fin n × Fin d) ℝ :=
  fun k ia => R ia.1 k ia.2

def Orthogonal (R : Rotation d) : Prop := R.transpose * R = 1

def inner (A B : Residual d m) : ℝ := ∑ r, ∑ t, A r t * B r t

def objective (A : Input n d m) (R : Fin n → Rotation d) : ℝ :=
  inner (concatenate R * A) (concatenate R * A)

def baseline (A : Input n d m) : ℝ := ∑ i, inner (block A i) (block A i)

def rowInner (A : Input n d m) (i j : Fin n) (a b : Fin d) : ℝ :=
  ∑ t, A (i, a) t * A (j, b) t

def score (A : Input n d m) (e : Pair n d) : ℝ :=
  |rowInner A e.1.1 e.1.2 e.2.1 e.2.2|

def possible (n d : ℕ) : Finset (Pair n d) :=
  univ.filter fun e => e.1.1 ≠ e.1.2

def selectLargest {E : Type} (f : E → ℝ) : List E → Option E
  | [] => none
  | x :: xs =>
    match selectLargest f xs with
    | none => some x
    | some y => some (if f y ≤ f x then x else y)

def negativeSign (x : ℝ) : ℝ := if 0 ≤ x then -1 else 1

def signedPermutation (p : Equiv.Perm (Fin d)) (s : Fin d → ℝ) : Rotation d :=
  fun r a => if a = p r then s r else 0

def secondRotation (A : Input n d m) (e : Pair n d) : Rotation d :=
  let p := Equiv.swap e.2.1 e.2.2
  signedPermutation p fun r => negativeSign (rowInner A e.1.1 e.1.2 r (p r))

def remaining (todo : List (Fin n)) : Finset (Fin n) := univ \ todo.toFinset

def subtotal (A : Input n d m) (R : Fin n → Rotation d)
    (s : Finset (Fin n)) : Residual d m := ∑ i ∈ s, R i * block A i

def fill (A : Input n d m) : List (Fin n) → (Fin n → Rotation d) → (Fin n → Rotation d)
  | [], R => R
  | i :: is, R =>
    let x := inner (subtotal A R (remaining (i :: is))) (block A i)
    let S := signedPermutation (Equiv.refl (Fin d)) fun _ => negativeSign x
    fill A is (Function.update R i S)

def approximate (A : Input n d m) : Fin n → Rotation d :=
  match selectLargest (score A) (possible n d).toList with
  | none => fill A univ.toList (fun _ => 1)
  | some e =>
    fill A (univ \ {e.1.1, e.1.2}).toList
      (fun k => if k = e.1.2 then secondRotation A e else 1)

def denominator (n d : ℕ) : ℝ := 1 + (n : ℝ)^2 * (d : ℝ)^3

/-- The algorithm attains at least a (1/(1+n^2d^3)) fraction of the
improvement over the diagonal cost of every feasible family. -/
def BlockApproximation : Prop :=
  ∀ (n d m : ℕ) (A : Input n d m),
    (∀ i, Orthogonal (approximate A i)) ∧
    ∀ S : Fin n → Rotation d, (∀ i, Orthogonal (S i)) →
      baseline A - objective A S ≤
        denominator n d * (baseline A - objective A (approximate A))

def fromOriginal (A : Matrix (Fin (n*d)) (Fin m) ℝ) : Input n d m :=
  A.submatrix finProdFinEquiv id

def originalConcatenation (R : Fin n → Rotation d) : Matrix (Fin d) (Fin (n*d)) ℝ :=
  (concatenate R).submatrix id finProdFinEquiv.symm

def originalCost (A : Matrix (Fin (n*d)) (Fin m) ℝ) (R : Fin n → Rotation d) : ℝ :=
  ‖originalConcatenation R * A‖ ^ 2

def approximateOriginal (A : Matrix (Fin (n*d)) (Fin m) ℝ) : Fin n → Rotation d :=
  approximate (fromOriginal A)

theorem main :
    ∀ (n d m : ℕ) (A : Matrix (Fin (n*d)) (Fin m) ℝ),
      (∀ i, Orthogonal (approximateOriginal A i)) ∧
      ∀ S : Fin n → Rotation d, (∀ i, Orthogonal (S i)) →
        ‖A‖ ^ 2 - originalCost A S ≤
          denominator n d * (‖A‖ ^ 2 - originalCost A (approximateOriginal A)) := by
  sorry

end
end OMA.S_mo_412564
