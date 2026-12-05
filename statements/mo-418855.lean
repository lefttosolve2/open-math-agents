import Mathlib

/-!
# Stability of successive minima with respect to the metric on the space of lattices

Source: https://mathoverflow.net/questions/418855
Credit: @marcusbuffett

For dimensions at least two, the proposed invariant Riemannian metric
on SL(n, ℝ)/SL(n, ℤ) is obstructed at the identity coset. Its tangent
space is the space of trace-zero matrices, and the stabilizer acts
on it by conjugation. The theorem rules out even a positive-definite
bilinear form on this tangent space invariant under that action.
-/

namespace OMA.S_mo_418855

open Matrix

abbrev Tangent (n : ℕ) := LinearMap.ker
  (Matrix.traceLinearMap (n := Fin n) (R := ℝ) (α := ℝ))

def isotropy {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℤ) (X : Tangent n) :
    Tangent n :=
  let r := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g
  ⟨r.val * X.val * (r⁻¹).val, by
    change trace (r.val * X.val * (r⁻¹).val) = 0
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    exact X.property⟩

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ¬ ∃ B : LinearMap.BilinForm ℝ (Tangent n),
        (∀ X : Tangent n, X ≠ 0 → 0 < B X X) ∧
        (∀ (g : Matrix.SpecialLinearGroup (Fin n) ℤ) (X Y : Tangent n),
          B (isotropy g X) (isotropy g Y) = B X Y) := by
  sorry

end OMA.S_mo_418855
