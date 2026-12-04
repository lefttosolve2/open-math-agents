import OMAStatements.S_mo_282000

namespace OMA.P_mo_282000
open OMA.S_mo_282000

theorem solution : ∀ (K : Type*) [Field K] (a b c d : K),
  a*d=b*c ↔ ∃ p q r s : K, a=p*r ∧ b=p*s ∧ c=q*r ∧ d=q*s := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · exact ⟨0, 1, c, d, by simp [ha], by simp [hb], by simp, by simp⟩
      · have hc : c = 0 := by
          have : b * c = 0 := by rw [← h, ha, zero_mul]
          exact (mul_eq_zero.mp this).resolve_left hb
        exact ⟨b, d, 0, 1, by simp [ha], by simp, by simp [hc], by simp⟩
    · refine ⟨1, c / a, a, b, by simp, by simp, ?_, ?_⟩
      · field_simp [ha]
      · field_simp [ha]; linear_combination h
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring

end OMA.P_mo_282000

theorem OMA.solution : type_of% @OMA.S_mo_282000.main := OMA.P_mo_282000.solution
