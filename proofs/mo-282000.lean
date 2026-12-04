import OMAStatements.S_mo_282000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst a
        subst b
        refine ⟨0, 1, c, d, ?_, ?_, ?_, ?_⟩ <;> simp
      · have hc : c = 0 := by
          have hz : b * c = 0 := by simpa [ha] using h.symm
          exact (mul_eq_zero.mp hz).resolve_left hb
        subst a
        subst c
        refine ⟨b, d, 0, 1, ?_, ?_, ?_, ?_⟩ <;> simp
    · refine ⟨a, c, 1, b / a, ?_, ?_, ?_, ?_⟩
      · ring
      · field_simp
      · ring
      · symm
        calc
          c * (b / a) = (b * c) / a := by ring
          _ = (a * d) / a := by rw [h]
          _ = d := by field_simp
  · rintro ⟨p, q, r, s, ha, hb, hc, hd⟩
    rw [ha, hb, hc, hd]
    ring
