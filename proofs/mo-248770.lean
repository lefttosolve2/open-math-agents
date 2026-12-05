import OMAStatements.S_mo_248770
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_248770.main := by
  refine ⟨?_, ?_⟩
  · intro c p hp q hq a b ha hb hab
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    refine ⟨?_, ?_⟩
    · show c ≤ a * p.1 + b * q.1
      calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
        _ ≤ a * p.1 + b * q.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 ha) (mul_le_mul_of_nonneg_left hq1 hb)
    · show a * p.2 + b * q.2 = 4 * (a * p.1 + b * q.1)
      rw [hp2, hq2]
      ring
  · intro l hl
    refine ⟨by positivity, by ring⟩
