import OMAStatements.S_mse_4251461
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4251461.main := by
  intro x
  constructor
  · rintro ⟨h1, h2⟩
    have ht : 0 < 2 * x - 4 := inv_pos.mp h1
    have hm := mul_inv_cancel₀ ht.ne'
    by_contra hc
    push_neg at hc
    nlinarith [hm, h1, h2, ht]
  · intro h
    have ht : 0 < 2 * x - 4 := by linarith
    have hm := mul_inv_cancel₀ ht.ne'
    have hp := inv_pos.mpr ht
    refine ⟨hp, ?_⟩
    by_contra hc
    push_neg at hc
    nlinarith
