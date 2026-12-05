import OMAStatements.S_mo_255268
open OMA.S_mo_255268
open Real MeasureTheory
namespace OMAAux_S_mo_255268
open Real MeasureTheory
theorem main_aux : (∫ t in (0 : ℝ)..(2 * π), (cos t)^4) = 3*π/4 ∧
  ∀ C : ℝ, 2*π ≤ C^4 * (∫ t in (0 : ℝ)..(2 * π), (cos t)^4) → 8/3 ≤ C^4  := by
  have h : (∫ t in (0 : ℝ)..(2 * π), (cos t)^4) = 3*π/4 := by
    have e4 := integral_cos_pow (a := 0) (b := 2*π) 2
    have e2 := integral_cos_pow (a := 0) (b := 2*π) 0
    simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero, zero_div, zero_add, pow_zero] at e4 e2
    rw [show (2:ℕ)+2 = 4 from rfl] at e4
    rw [e4, e2]
    simp
    ring
  refine ⟨h, fun C hC => ?_⟩
  rw [h] at hC
  have := Real.pi_pos
  by_contra hc
  push Not at hc
  nlinarith
end OMAAux_S_mo_255268

theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by exact @OMAAux_S_mo_255268.main_aux
