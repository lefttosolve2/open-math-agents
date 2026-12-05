import OMAStatements.S_mo_222682
import Mathlib

-- Proof against a statement another account has sent (pull request 155754); not merged yet.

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
    subst hb; subst hc
    have ha : (a - 1) * (a + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp ha with h | h
    · have ha1 : a = 1 := by linear_combination h
      subst ha1
      left
      refine ⟨rfl, rfl, rfl, ?_⟩
      linear_combination h5
    · have ha1 : a = -1 := by linear_combination h
      subst ha1
      right
      refine ⟨rfl, rfl, rfl, ?_⟩
      linear_combination -h5
