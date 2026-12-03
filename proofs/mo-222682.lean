import OMAStatements.S_mo_222682

namespace OMA.P_mo_222682
open OMA.S_mo_222682

theorem solution : ∀ a b c d : ℂ,
    a ^ 2 + b * c = 1 → b * (a + d) = 0 → c * (a + d) = 0 →
    d ^ 2 + b * c = 1 → a * d - b * c = 1 →
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
    (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1) := by
  intro a b c d h1 h2 h3 h4 h5
  have hsum : (a + d) ^ 2 = 4 := by linear_combination h1 + h4 + 2 * h5
  have hne : a + d ≠ 0 := by
    intro hz; rw [hz] at hsum; norm_num at hsum
  have hb : b = 0 := (mul_eq_zero.mp h2).resolve_right hne
  have hc : c = 0 := (mul_eq_zero.mp h3).resolve_right hne
  have ha2 : a ^ 2 = 1 := by linear_combination h1 - c * hb
  have had : a * d = 1 := by linear_combination h5 + c * hb
  rcases sq_eq_one_iff.mp ha2 with rfl | rfl
  · left; exact ⟨rfl, hb, hc, by linear_combination had⟩
  · right; exact ⟨rfl, hb, hc, by linear_combination -had⟩

end OMA.P_mo_222682

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := OMA.P_mo_222682.solution
