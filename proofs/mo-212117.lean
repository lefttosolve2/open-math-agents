import OMAStatements.S_mo_212117
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

-- Problem: Writing the quotient of solutions of linear ODEs as the solution of a nonlinear ODE
-- (MathOverflow 212117)
-- Credit: @yhay81
-- (Y⁻¹)' = -Y⁻¹ Y' Y⁻¹ = -Y⁻¹ B (hasFDerivAt_ringInverse), then the noncommutative product
-- rule: U' = X' Y⁻¹ + X (Y⁻¹)' = A X Y⁻¹ - X Y⁻¹ B.

namespace OMA.P212117

theorem sol :
    ∀ (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (X Y A B : ℝ → R) (t : ℝ),
      HasDerivAt X (A t * X t) t → HasDerivAt Y (B t * Y t) t → IsUnit (Y t) →
        HasDerivAt (fun s => X s * Ring.inverse (Y s))
          (A t * (X t * Ring.inverse (Y t)) - X t * Ring.inverse (Y t) * B t) t := by
  intro R _ _ _ X Y A B t hX hY hu
  obtain ⟨u, hu⟩ := hu
  have hinv : HasDerivAt (fun s => Ring.inverse (Y s))
      ((-ContinuousLinearMap.mulLeftRight ℝ R ↑u⁻¹ ↑u⁻¹) (B t * Y t)) t := by
    have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu] at h1
    exact h1.comp_hasDerivAt t hY
  have hprod := hX.fun_mul hinv
  convert hprod using 1
  rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply, ← hu,
    Ring.inverse_unit]
  have e : (↑u⁻¹ : R) * (B t * ↑u) * ↑u⁻¹ = ↑u⁻¹ * B t := by
    rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  rw [e]
  noncomm_ring

end OMA.P212117

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := OMA.P212117.sol
