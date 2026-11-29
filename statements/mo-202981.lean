import Mathlib

/-!
# Exterior powers of primitive matrices

Source: https://mathoverflow.net/questions/202981

Question (MathOverflow 202981). Call a real square matrix `M` primitive when some power of it
has all entries strictly positive. Is every exterior power `∧^k M` of a primitive matrix `M`
again primitive?

An answer on the thread observes that the answer is no: the all-ones matrix `J` is primitive,
but every exterior power `∧^k J` with `k ≥ 2` is zero.

Conventions:
* `∧^k M` is written in the standard basis of `k`-element subsets of the index set, so its
  entry at `(s, t)` is the `k × k` minor of `M` with rows `s` and columns `t`, both listed in
  increasing order (the `k`-th compound matrix of `M`).
* `IsPrimitive A` means `∃ m, ∀ i j, 0 < (A ^ m) i j`, the asker's definition.
-/

namespace OMA.S_mo_202981

/-- The `k`-th exterior power (compound matrix) of an `n × n` real matrix, indexed by the
`k`-element subsets of `Fin n`; the entry at `(s, t)` is the minor with rows `s`, columns `t`. -/
noncomputable def extPow (k : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix {s : Finset (Fin n) // s.card = k} {s : Finset (Fin n) // s.card = k} ℝ :=
  Matrix.of fun s t => (M.submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2)).det

/-- A square real matrix is primitive when some power of it is entrywise strictly positive. -/
def IsPrimitive {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∃ m : ℕ, ∀ i j, 0 < (A ^ m) i j

/-- It is not true that every exterior power `∧^k M` (`1 ≤ k ≤ n`) of a primitive real
`n × n` matrix `M` is primitive. -/
theorem main :
    ¬ ∀ (n k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), 1 ≤ k → k ≤ n →
      IsPrimitive M → IsPrimitive (extPow k M) := by
  sorry

end OMA.S_mo_202981
