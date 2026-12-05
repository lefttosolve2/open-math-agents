import OMAStatements.S_mo_282000
open OMA.S_mo_282000
namespace OMAAux_S_mo_282000

theorem main_aux : ∀ (K : Type*) [Field K] (a b c d : K),
  a*d=b*c ↔ ∃ p q r s : K, a=p*r ∧ b=p*s ∧ c=q*r ∧ d=q*s  := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · have hbc : b * c = 0 := by rw [← h, ha, zero_mul]
      rcases mul_eq_zero.1 hbc with hb | hc
      · exact ⟨0, 1, c, d, by rw [ha, zero_mul], by rw [hb, zero_mul], by rw [one_mul], by rw [one_mul]⟩
      · exact ⟨b, d, 0, 1, by rw [ha, mul_zero], by rw [mul_one], by rw [hc, mul_zero], by rw [mul_one]⟩
    · refine ⟨a, c, 1, b / a, by ring, by field_simp, by ring, ?_⟩
      field_simp
      linear_combination h
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring
end OMAAux_S_mo_282000

theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by exact @OMAAux_S_mo_282000.main_aux
