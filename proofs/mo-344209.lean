import OMAStatements.S_mo_344209

namespace OMA.P_mo_344209

open OMA.S_mo_344209

theorem solution :
    (∀ u y : ℂ, y^2 = (u^2-1)^3+(u^2-1)^2 ↔
      y = (u^2-1)*u ∨ y = -((u^2-1)*u)) ∧
    (∀ u : ℂ, (u^2-1)*u = -((u^2-1)*u) ↔ u = 0 ∨ u = 1 ∨ u = -1) ∧
    (∀ u : ℂ, u = 0 ∨ u = 1 ∨ u = -1 → 3*u^2-1 ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u y
    have hfac : (u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2 = ((u ^ 2 - 1) * u) ^ 2 := by ring
    rw [hfac, sq_eq_sq_iff_eq_or_eq_neg]
  · intro u
    constructor
    · intro h
      have h0 : 2 * u * (u - 1) * (u + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h0 with h1 | h2
      · rcases mul_eq_zero.mp h1 with h3 | h4
        · rcases mul_eq_zero.mp h3 with h20 | hu0
          · norm_num at h20
          · exact Or.inl hu0
        · exact Or.inr (Or.inl (sub_eq_zero.mp h4))
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h2))
    · rintro (rfl | rfl | rfl) <;> ring
  · rintro u (rfl | rfl | rfl) <;> norm_num

end OMA.P_mo_344209

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := OMA.P_mo_344209.solution
