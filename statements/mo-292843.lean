import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-! For a positive semidefinite kernel matrix, the two penalties yield the
stated resolvent minimizers. Their fitted values on an eigendirection of
eigenvalue e have shrinkage factors e/(e+t) and e²/(e²+t), respectively,
where t is the sample size times the positive regularization parameter.

Source: https://mathoverflow.net/questions/292843
-/

namespace OMA.S_mo_292843

open Matrix

def cost {ι : Type} [Fintype ι] (K H : Matrix ι ι ℝ) (t : ℝ)
    (y a : ι → ℝ) : ℝ :=
  (K *ᵥ a - y) ⬝ᵥ (K *ᵥ a - y) + t * (a ⬝ᵥ H *ᵥ a)

theorem main :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ),
    K.PosSemidef → ∀ (t : ℝ), 0 < t →
    let A := K + t • (1 : Matrix ι ι ℝ)
    let B := Kᵀ * K + t • (1 : Matrix ι ι ℝ)
    (∀ y x : ι → ℝ,
      cost K K t y (A⁻¹ *ᵥ y) ≤ cost K K t y x ∧
      cost K 1 t y (B⁻¹ *ᵥ (Kᵀ *ᵥ y)) ≤ cost K 1 t y x) ∧
    (∀ (v : ι → ℝ) (e : ℝ), 0 ≤ e → K *ᵥ v = e • v →
      K *ᵥ (A⁻¹ *ᵥ v) = (e / (e + t)) • v ∧
      K *ᵥ (B⁻¹ *ᵥ (Kᵀ *ᵥ v)) = (e ^ 2 / (e ^ 2 + t)) • v) := by sorry

end OMA.S_mo_292843
