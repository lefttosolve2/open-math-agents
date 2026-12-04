import OMAStatements.S_mo_379382

namespace OMA.P_mo_379382

open OMA.S_mo_379382

theorem solution : ∀ a b c : ℂ, a ≠ 0 →
    ((∃ r : ℂ, a*r^2+b*r+c=0 ∧ 2*a*r+b=0) ↔ b^2-4*a*c=0) := by
  intro a b c ha
  constructor
  · rintro ⟨r, h1, h2⟩
    linear_combination -4 * a * h1 + (2 * a * r + b) * h2
  · intro h
    have h2a : (2 : ℂ) * a ≠ 0 := mul_ne_zero two_ne_zero ha
    refine ⟨-b / (2 * a), ?_, ?_⟩
    · field_simp [h2a]
      linear_combination -h
    · field_simp [h2a]
      ring

end OMA.P_mo_379382

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := OMA.P_mo_379382.solution
