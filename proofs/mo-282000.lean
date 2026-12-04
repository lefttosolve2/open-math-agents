import OMAStatements.S_mo_282000
import Mathlib

/- If `a ≠ 0` use `(p, q, r, s) = (1, c / a, a, b)`; if `a = 0` then `b = 0` or `c = 0` and a
degenerate factorization works. -/
theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha
      have h0 : b * c = 0 := by
        rw [← h]
        ring
      rcases mul_eq_zero.mp h0 with rfl | rfl
      · exact ⟨0, 1, c, d, by ring, by ring, by ring, by ring⟩
      · exact ⟨b, d, 0, 1, by ring, by ring, by ring, by ring⟩
    · refine ⟨1, c / a, a, b, by ring, by ring, by field_simp, ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      linear_combination h
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring
