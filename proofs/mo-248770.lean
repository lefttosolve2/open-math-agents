import OMAStatements.S_mo_248770
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248770.main := by
  constructor
  · intro c p hp q hq u v hu hv huv
    rcases hp with ⟨hp1, hp2⟩
    rcases hq with ⟨hq1, hq2⟩
    constructor
    · change c ≤ u * p.1 + v * q.1
      calc
        c = u * c + v * c := by rw [← add_mul, huv, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hp1 hu) (mul_le_mul_of_nonneg_left hq1 hv)
    · change u * p.2 + v * q.2 = 4 * (u * p.1 + v * q.1)
      rw [hp2, hq2]
      ring
  · intro l hl
    constructor
    · exact pow_pos (div_pos Real.pi_pos hl) 2
    · ring
