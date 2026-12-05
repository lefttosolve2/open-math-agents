import OMAStatements.S_mo_239046
import Mathlib

/-!
# Proof of hyperbolic radial-density ratio tending to zero (`mo-239046`)

Using `Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2)`, for `r > 0`
the integrand equals `(Real.cosh (r / 2))⁻¹ ^ 4`, which tends to `0` as
`r → ∞` since `Real.cosh (r / 2) ≥ Real.exp (r / 2) / 2 → ∞`.
-/

namespace OMA.P_mo_239046

open Filter
open scoped Topology

private lemma solve_main :
    Tendsto (fun r : ℝ => (2 * Real.sinh (r / 2) / Real.sinh r) ^ 4)
      atTop (𝓝 0) := by
  have hcosh : Tendsto (fun r : ℝ => Real.cosh (r / 2)) atTop atTop := by
    have hexp : Tendsto (fun r : ℝ => Real.exp (r / 2) / 2) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).atTop_div_const two_pos
    refine tendsto_atTop_mono (fun r => ?_) hexp
    rw [Real.cosh_eq]
    have hpos : 0 < Real.exp (-(r / 2)) := Real.exp_pos _
    linarith
  have hinv : Tendsto (fun r : ℝ => (Real.cosh (r / 2))⁻¹ ^ 4) atTop (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ => (Real.cosh (r / 2))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hcosh
    simpa using h0.pow 4
  have heq :
      (fun r : ℝ => (Real.cosh (r / 2))⁻¹ ^ 4) =ᶠ[atTop]
        (fun r : ℝ => (2 * Real.sinh (r / 2) / Real.sinh r) ^ 4) := by
    rw [Filter.EventuallyEq, eventually_atTop]
    refine ⟨1, fun r hr => ?_⟩
    have hr_pos : 0 < r := by linarith
    have hsinh_ne : Real.sinh (r / 2) ≠ 0 :=
      ne_of_gt (Real.sinh_pos_iff.mpr (half_pos hr_pos))
    have hcosh_ne : Real.cosh (r / 2) ≠ 0 := ne_of_gt (Real.cosh_pos (r / 2))
    have hdbl : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
      have := Real.sinh_two_mul (r / 2)
      simpa [two_mul] using this
    rw [hdbl]
    congr 1
    field_simp [hsinh_ne, hcosh_ne]
  exact Tendsto.congr' heq hinv

end OMA.P_mo_239046

theorem OMA.solution : type_of% @OMA.S_mo_239046.main :=
  OMA.P_mo_239046.solve_main
