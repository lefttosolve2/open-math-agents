import OMAStatements.S_mo_222682
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d h1 h2 h3 h4 h5
  by_cases had : a + d = 0
  · exfalso
    have hd : d = -a := by linear_combination had
    subst hd
    have : (2 : ℂ) = 0 := by linear_combination -h1 - h5
    norm_num at this
  · have hb : b = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h had
    have hc : c = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exact absurd h had
    subst hb hc
    have had2 : (a - d) ^ 2 = 0 := by linear_combination h1 + h4 - 2 * h5
    have hda : d = a := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp had2
      linear_combination -this
    subst hda
    have : (d - 1) * (d + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · left; refine ⟨?_, rfl, rfl, ?_⟩ <;> linear_combination h
    · right; refine ⟨?_, rfl, rfl, ?_⟩ <;> linear_combination h
