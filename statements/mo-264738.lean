import Mathlib

theorem main (n : ℕ) (A C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsDiag) (b x : Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) :
    (A.mulVec x + b + C.mulVec x⁻¹ = 0) ↔
    (x * A.mulVec x + (Matrix.diagonal b).mulVec x + (fun i => C i i) = 0) := by
  sorry