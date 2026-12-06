import OMAStatements.S_mo_466934
import Mathlib

/-!
# Proof for MathOverflow 466934

Proves `OMA.S_mo_466934.main`: verifies the spherical coordinate identities and partial
derivatives of `F(s, r) = (cos r * cos s, cos r * sin s, sin r)` using `Real.cos_sq_add_sin_sq`
and standard `HasDerivAt` rules.
-/

namespace OMA.P_mo_466934

private theorem proof_main : ∀ (s r : ℝ),
    (Real.cos r * Real.cos s) ^ 2 + (Real.cos r * Real.sin s) ^ 2 + (Real.sin r) ^ 2 = 1 ∧
    (-Real.cos r * Real.sin s) ^ 2 + (Real.cos r * Real.cos s) ^ 2 = (Real.cos r) ^ 2 ∧
    (-Real.sin r * Real.cos s) ^ 2 + (-Real.sin r * Real.sin s) ^ 2 + (Real.cos r) ^ 2 = 1 ∧
    (-Real.cos r * Real.sin s) * (-Real.sin r * Real.cos s) +
      (Real.cos r * Real.cos s) * (-Real.sin r * Real.sin s) = 0 ∧
    HasDerivAt (fun t => Real.cos r * Real.cos t) (-Real.cos r * Real.sin s) s ∧
    HasDerivAt (fun t => Real.cos r * Real.sin t) (Real.cos r * Real.cos s) s ∧
    HasDerivAt (fun t => Real.cos t * Real.cos s) (-Real.sin r * Real.cos s) r ∧
    HasDerivAt (fun t => Real.cos t * Real.sin s) (-Real.sin r * Real.sin s) r ∧
    HasDerivAt Real.sin (Real.cos r) r := by
  intro s r
  have hs : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
  have hr : Real.cos r ^ 2 + Real.sin r ^ 2 = 1 := Real.cos_sq_add_sin_sq r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      (Real.cos r * Real.cos s) ^ 2 + (Real.cos r * Real.sin s) ^ 2 + Real.sin r ^ 2
          = Real.cos r ^ 2 * (Real.cos s ^ 2 + Real.sin s ^ 2) + Real.sin r ^ 2 := by ring
      _ = Real.cos r ^ 2 * 1 + Real.sin r ^ 2 := by rw [hs]
      _ = 1 := by linarith
  · calc
      (-Real.cos r * Real.sin s) ^ 2 + (Real.cos r * Real.cos s) ^ 2
          = Real.cos r ^ 2 * (Real.cos s ^ 2 + Real.sin s ^ 2) := by ring
      _ = Real.cos r ^ 2 := by rw [hs, mul_one]
  · calc
      (-Real.sin r * Real.cos s) ^ 2 + (-Real.sin r * Real.sin s) ^ 2 + Real.cos r ^ 2
          = Real.sin r ^ 2 * (Real.cos s ^ 2 + Real.sin s ^ 2) + Real.cos r ^ 2 := by ring
      _ = Real.sin r ^ 2 * 1 + Real.cos r ^ 2 := by rw [hs]
      _ = 1 := by linarith
  · ring
  · simpa [mul_neg] using (Real.hasDerivAt_cos s).const_mul (Real.cos r)
  · exact (Real.hasDerivAt_sin s).const_mul (Real.cos r)
  · exact (Real.hasDerivAt_cos r).mul_const (Real.cos s)
  · exact (Real.hasDerivAt_cos r).mul_const (Real.sin s)
  · exact Real.hasDerivAt_sin r

end OMA.P_mo_466934

/-- Proves `OMA.S_mo_466934.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_466934.main :=
  OMA.P_mo_466934.proof_main
