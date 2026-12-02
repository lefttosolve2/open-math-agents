import OMAStatements.S_mo_52355
import Mathlib

open OMA.S_mo_52355

theorem OMA.solution : type_of% @OMA.S_mo_52355.main := by
  intro q h0 h1 h2
  have hq2 : q ^ 2 ≠ 1 := by
    intro h
    have : (q - 1) * (q + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact h1 (by linarith)
    · exact h2 (by linarith)
  have hpos : 0 < q ^ 2 := by positivity
  have hA : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq2
  have hB : 0 < q ^ 10 + q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1 := by positivity
  have h12 : q ^ 12 - 1 ≠ 0 := by
    have e : q ^ 12 - 1 = (q ^ 2 - 1) * (q ^ 10 + q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) := by ring
    rw [e]
    exact mul_ne_zero hA hB.ne'
  have hC : 0 < 1 - q ^ 2 + q ^ 4 := by nlinarith [sq_nonneg (q ^ 2 - 1)]
  have hd : q - q⁻¹ ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    apply hq2
    field_simp at h
    linarith
  have h6 : q ^ 6 - (q ^ 6)⁻¹ ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    apply h12
    field_simp at h
    linarith
  unfold qint
  rw [div_eq_div_iff (by
      apply div_ne_zero h6 hd) hC.ne']
  field_simp
  ring
