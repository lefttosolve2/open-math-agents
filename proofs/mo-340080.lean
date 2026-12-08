import OMAStatements.S_mo_340080
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_340080.main := by
  intro F hF
  let H : ℂ → ℂ := fun z => z * Complex.sin (z * (Real.pi : ℂ))
  have hHdiff : Differentiable ℂ H := by
    unfold H
    fun_prop
  have hH_even : ∀ z : ℂ, H (-z) = H z := by
    intro z
    unfold H
    have harg : (-z) * (Real.pi : ℂ) = -(z * (Real.pi : ℂ)) := by ring
    rw [harg, Complex.sin_neg]
    ring
  have hH_int : ∀ n : ℤ, H (n : ℂ) = 0 := by
    intro n
    unfold H
    rw [Complex.sin_int_mul_pi]
    ring
  refine ⟨fun z => F z + H z, ?_, ?_, ?_, ?_⟩
  · exact hF.add hHdiff
  · intro hGF
    have h0 : F (1 / 2 : ℂ) + H (1 / 2 : ℂ) = F (1 / 2 : ℂ) := by
      simpa using congrFun hGF (1 / 2 : ℂ)
    have hH0 : H (1 / 2 : ℂ) = 0 := by
      have h0' : F (1 / 2 : ℂ) + H (1 / 2 : ℂ) = F (1 / 2 : ℂ) + 0 := by
        simpa using h0
      exact add_left_cancel h0'
    have hHval : H (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      unfold H
      have harg : (1 / 2 : ℂ) * (Real.pi : ℂ) = (Real.pi : ℂ) / 2 := by ring
      rw [harg, Complex.sin_pi_div_two]
      ring
    rw [hHval] at hH0
    have hne : (1 / 2 : ℂ) ≠ 0 := by norm_num
    exact hne hH0
  · intro n
    change F (n : ℂ) + H (n : ℂ) = F (n : ℂ)
    rw [hH_int n, add_zero]
  · apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    change (Complex.I * ((F ((x : ℂ) * Complex.I) + H ((x : ℂ) * Complex.I)) -
        (F (-(x : ℂ) * Complex.I) + H (-(x : ℂ) * Complex.I)))) /
        (((Real.exp (2 * Real.pi * x) - 1 : ℝ) : ℂ)) =
      (Complex.I * (F ((x : ℂ) * Complex.I) - F (-(x : ℂ) * Complex.I))) /
        (((Real.exp (2 * Real.pi * x) - 1 : ℝ) : ℂ))
    have hxH : H (-(x : ℂ) * Complex.I) = H ((x : ℂ) * Complex.I) := by
      simpa [neg_mul] using hH_even ((x : ℂ) * Complex.I)
    rw [hxH]
    ring
