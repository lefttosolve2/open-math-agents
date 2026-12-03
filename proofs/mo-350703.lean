import OMAStatements.S_mo_350703

namespace OMA.P_mo_350703
open OMA.S_mo_350703

theorem solution : ∀ a b c d : ℤ,
    (∀ x y : ℤ, (a*x+b*y)*(c*x+d*y)=x*y) →
    (b=0 ∧ c=0 ∧ a*d=1) ∨ (a=0 ∧ d=0 ∧ b*c=1) := by
  intro a b c d h
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  simp only [mul_one, mul_zero, add_zero, zero_add] at h10 h01 h11
  rcases mul_eq_zero.mp h10 with rfl | rfl
  · rcases mul_eq_zero.mp h01 with rfl | rfl
    · simp at h11
    · right; refine ⟨rfl, rfl, ?_⟩; linarith
  · rcases mul_eq_zero.mp h01 with rfl | rfl
    · left; refine ⟨rfl, rfl, ?_⟩; linarith
    · simp at h11

end OMA.P_mo_350703

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := OMA.P_mo_350703.solution
