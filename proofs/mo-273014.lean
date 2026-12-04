import OMAStatements.S_mo_273014
open MeasureTheory
open OMA.S_mo_273014
namespace OMAAux_S_mo_273014

theorem main_aux :
    ∃ I : Set ℝ, I = Set.Ioo (3 / 5 : ℝ) (4 / 5 : ℝ) ∧
      0 < volume I ∧ ∀ u ∈ I, ∃ T : ℝ, 0 < T ∧
        radialSq u T = (1 / 8 : ℝ)^2 ∧
        ∀ t ∈ Set.Ioo 0 T,
          (1 / 16 : ℝ)^2 < radialSq u t ∧ radialSq u t < (1 / 8 : ℝ)^2  := by
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [Real.volume_Ioo]
    norm_num
  · intro u hu
    have hu1 : (3:ℝ)/5 < u := hu.1
    have hu2 : u < 4/5 := hu.2
    have h1 : 0 < 1 - u^2 := by nlinarith
    have s0 : 0 < Real.sqrt (1 - u^2) := Real.sqrt_pos.mpr h1
    have s2 : Real.sqrt (1 - u^2)^2 = 1 - u^2 := Real.sq_sqrt h1.le
    have key : ∀ t, radialSq u t = (1/8)^2 + t * (t - Real.sqrt (1 - u^2)/4) := by
      intro t
      unfold radialSq
      linear_combination t^2 * s2
    refine ⟨Real.sqrt (1 - u^2)/4, by positivity, ?_, ?_⟩
    · rw [key]; ring
    · intro t ht
      obtain ⟨t0, t1⟩ := ht
      rw [key]
      constructor
      · nlinarith [sq_nonneg (t - Real.sqrt (1 - u^2)/8)]
      · nlinarith [mul_pos t0 (sub_pos.mpr t1)]
end OMAAux_S_mo_273014

theorem OMA.solution : type_of% @OMA.S_mo_273014.main := by exact @OMAAux_S_mo_273014.main_aux
