import OMAStatements.S_mo_273014
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273014.main := by
  refine ⟨Set.Ioo (3 / 5 : ℝ) (4 / 5 : ℝ), rfl, ?_, ?_⟩
  · rw [Real.volume_Ioo]
    apply ENNReal.ofReal_pos.mpr
    norm_num
  · intro u hu
    obtain ⟨hu1, hu2⟩ := hu
    have hu3 : 9 / 25 < u ^ 2 := by nlinarith
    have h1 : 0 < 1 - u ^ 2 := by nlinarith
    have hs : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1
    have hs2 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1.le
    have key : ∀ t : ℝ, OMA.S_mo_273014.radialSq u t
        = 1 / 64 + t * (t - Real.sqrt (1 - u ^ 2) / 4) := by
      intro t
      unfold OMA.S_mo_273014.radialSq
      linear_combination (t ^ 2) * hs2
    refine ⟨Real.sqrt (1 - u ^ 2) / 4, by positivity, ?_, ?_⟩
    · rw [key]
      norm_num
    · intro t ht
      obtain ⟨ht0, ht1⟩ := ht
      rw [key]
      constructor
      · nlinarith [sq_nonneg (t - Real.sqrt (1 - u ^ 2) / 8), hs2, hu3]
      · nlinarith
