import OMAStatements.S_mo_478650
import Mathlib

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  rintro ⟨μ, h⟩
  let g (x y : ℝ) := Real.exp (-x * y - y ^ 2)
  have hform (x : ℝ) (hx : 0 ≤ x) : ∫ y in Ioi (0 : ℝ), g x y = μ := by
    have hf (y : ℝ) :
        Real.exp (-(x + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2) =
          Real.exp (-x ^ 2 / 2) * g x y := by
      dsimp [g]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hh := h x hx
    simp only [hf, integral_const_mul] at hh
    apply mul_left_cancel₀ (Real.exp_ne_zero (-x ^ 2 / 2))
    rw [hh, mul_comm]
  have hlt (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : g 1 y < g 0 y := by
    dsimp [g]
    apply Real.exp_lt_exp.mpr
    simp only [neg_zero, zero_mul, neg_mul, one_mul]
    linarith [show 0 < y from hy]
  have h₀ : IntegrableOn (g 0) (Ioi (0 : ℝ)) volume := by
    apply Integrable.integrableOn
    simpa [g] using (integrable_exp_neg_mul_sq (b := 1) (by norm_num))
  have h₁ : IntegrableOn (g 1) (Ioi (0 : ℝ)) volume := by
    apply h₀.mono' (by dsimp [g]; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (hlt y hy).le
  have hpos : 0 < ∫ y in Ioi (0 : ℝ), g 0 y - g 1 y := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (μ := volume) (f := fun y => g 0 y - g 1 y) ?_ (h₀.sub h₁)).2
    · have hsubset : Ioi (0 : ℝ) ⊆ Function.support (fun y => g 0 y - g 1 y) ∩ Ioi 0 :=
        fun y hy => ⟨ne_of_gt (sub_pos.mpr (hlt y hy)), hy⟩
      exact (by simp [Real.volume_Ioi] : 0 < volume (Ioi (0 : ℝ))).trans_le (measure_mono hsubset)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact sub_nonneg.mpr (hlt y hy).le
  rw [integral_sub h₀ h₁, hform 0 (by norm_num), hform 1 (by norm_num), sub_self] at hpos
  exact (lt_irrefl _ hpos)
