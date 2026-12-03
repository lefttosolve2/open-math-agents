import OMAStatements.S_mo_316726

namespace OMA.P_mo_316726

open OMA.S_mo_316726

theorem solution :
    (∀ l m : ℂ, (∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧ v = u ∧ v * l = m * u) ↔ l = m) ∧
    (∀ l u v : ℂ, v = u → v * l = l * u → u ^ 2 = u → v ^ 2 = v →
      (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1)) := by
  constructor
  · intro l m
    constructor
    · rintro ⟨u, v, hu, _, rfl, h⟩
      have hmul : v * (l - m) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hu)
    · rintro rfl
      exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by ring⟩
  · intro l u v hvu _ hu2 _
    subst hvu
    have hfac : v * (v - 1) = 0 := by linear_combination hu2
    rcases mul_eq_zero.mp hfac with rfl | h1
    · exact Or.inl ⟨rfl, rfl⟩
    · have hv1 : v = 1 := sub_eq_zero.mp h1
      subst hv1
      exact Or.inr ⟨rfl, rfl⟩

end OMA.P_mo_316726

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := OMA.P_mo_316726.solution
