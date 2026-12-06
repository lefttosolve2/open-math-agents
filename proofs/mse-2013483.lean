import OMAStatements.S_mse_2013483
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2013483.main := by
  intro H K hH hK
  obtain ⟨a, haH, ha0⟩ := H.bot_or_exists_ne_zero.resolve_left hH
  obtain ⟨b, hbK, hb0⟩ := K.bot_or_exists_ne_zero.resolve_left hK
  have hzm : ∀ (S : AddSubgroup ℚ) (q : ℚ) (z : ℤ), q ∈ S → (z : ℚ) * q ∈ S := by
    intro S q z hq
    have := S.zsmul_mem hq z
    rwa [zsmul_eq_mul] at this
  have hnum : ∀ (S : AddSubgroup ℚ) (q : ℚ), q ∈ S → (q.num : ℚ) ∈ S := by
    intro S q hq
    have := hzm S q q.den hq
    rwa [Int.cast_natCast, Rat.den_mul_eq_num] at this
  refine ⟨(a.num : ℚ) * b.num, ?_, ?_, ?_⟩
  · have h1 : a.num ≠ 0 := Rat.num_ne_zero.mpr ha0
    have h2 : b.num ≠ 0 := Rat.num_ne_zero.mpr hb0
    exact_mod_cast mul_ne_zero h1 h2
  · rw [mul_comm]
    exact hzm H _ _ (hnum H a haH)
  · exact hzm K _ _ (hnum K b hbK)
