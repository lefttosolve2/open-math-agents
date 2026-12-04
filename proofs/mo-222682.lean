import OMAStatements.S_mo_222682
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d h1 h2 h3 h4 h5
  have had : a + d ≠ 0 := by
    intro h
    have hd : d = -a := by linear_combination h
    subst hd
    have h2' : (2 : ℂ) = 0 := by linear_combination (-1 : ℂ) * h1 + (-1 : ℂ) * h5
    norm_num at h2'
  have hb : b = 0 := (mul_eq_zero.mp h2).resolve_right had
  have hc : c = 0 := (mul_eq_zero.mp h3).resolve_right had
  subst hb
  subst hc
  have ha : (a - 1) * (a + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp ha with h | h
  · left
    have ha1 : a = 1 := by linear_combination h
    subst ha1
    refine ⟨rfl, rfl, rfl, ?_⟩
    linear_combination h5
  · right
    have ha1 : a = -1 := by linear_combination h
    subst ha1
    refine ⟨rfl, rfl, rfl, ?_⟩
    linear_combination (-1 : ℂ) * h5
