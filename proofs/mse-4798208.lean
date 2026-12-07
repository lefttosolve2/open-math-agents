import OMAStatements.S_mse_4798208
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4798208.main := by
  intro a b c d
  rw [LinearIndependent.pair_iff]
  constructor
  · intro hli hz
    have h1 := hli d (-c) (by
      ext i
      fin_cases i <;> simp <;> first | linear_combination hz | ring)
    have h2 := hli b (-a) (by
      ext i
      fin_cases i <;> simp <;> first | linear_combination (-1 : ℝ) * hz | ring)
    have hc' : c = 0 := neg_eq_zero.mp h1.2
    have ha' : a = 0 := neg_eq_zero.mp h2.2
    exact one_ne_zero (hli 1 0 (by
      ext i
      fin_cases i <;> simp [ha', hc'])).1
  · intro h s t hst
    have e0 := congrFun hst 0
    have e1 := congrFun hst 1
    simp at e0 e1
    have hs : s * (a * d - b * c) = 0 := by linear_combination d * e0 - b * e1
    have ht : t * (a * d - b * c) = 0 := by linear_combination a * e1 - c * e0
    exact ⟨(mul_eq_zero.mp hs).resolve_right h, (mul_eq_zero.mp ht).resolve_right h⟩
