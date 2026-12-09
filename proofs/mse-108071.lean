import OMAStatements.S_mse_108071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_108071.main := by
  intro z
  rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff, Zsqrtd.norm_def]
  obtain ⟨a, b⟩ := z
  simp only
  constructor
  · intro h
    have hn : a * a + b * b = 1 := by
      rcases h with h | h <;> nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    have ha1 : -1 ≤ a := by nlinarith [mul_self_nonneg b]
    have ha2 : a ≤ 1 := by nlinarith [mul_self_nonneg b]
    have hb1 : -1 ≤ b := by nlinarith [mul_self_nonneg a]
    have hb2 : b ≤ 1 := by nlinarith [mul_self_nonneg a]
    interval_cases a <;> interval_cases b <;> simp_all <;> decide
  · rintro (h | h | h | h) <;> rw [Zsqrtd.ext_iff] at h <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> norm_num
