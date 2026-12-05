import OMAStatements.S_mse_1730327
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1730327.main := by
  intro a b c ha hb hc
  by_cases h : c ≤ a ∧ c ≤ b
  · refine ⟨a ^ 2 + b ^ 2 - c ^ 2, 2 * a * c, 2 * b * c, ?_, mul_pos (mul_pos two_pos ha) hc, mul_pos (mul_pos two_pos hb) hc, by ring⟩
    nlinarith [mul_le_mul h.2 h.2 hc.le hb.le, mul_pos ha ha]
  · by_cases h' : a ≤ b ∧ a ≤ c
    · refine ⟨b ^ 2 + c ^ 2 - a ^ 2, 2 * a * b, 2 * a * c, ?_, mul_pos (mul_pos two_pos ha) hb, mul_pos (mul_pos two_pos ha) hc, by ring⟩
      nlinarith [mul_le_mul h'.1 h'.1 ha.le hb.le, mul_pos hc hc]
    · push_neg at h h'
      have hb1 : b ≤ a := by
        by_contra hh
        push_neg at hh
        have e1 := h' hh.le
        have e2 := h e1.le
        linarith
      have hb2 : b ≤ c := by
        by_contra hh
        push_neg at hh
        by_cases hca : c ≤ a
        · linarith [h hca]
        · push_neg at hca
          linarith [h' (by linarith)]
      refine ⟨a ^ 2 + c ^ 2 - b ^ 2, 2 * a * b, 2 * b * c, ?_, mul_pos (mul_pos two_pos ha) hb, mul_pos (mul_pos two_pos hb) hc, by ring⟩
      nlinarith [mul_le_mul hb1 hb1 hb.le ha.le, mul_pos hc hc]
