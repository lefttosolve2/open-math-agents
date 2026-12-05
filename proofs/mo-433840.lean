import OMAStatements.S_mo_433840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  refine ⟨by simp, ?_⟩
  intro b hb h
  rw [← mul_inv, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_inv] at h
  have h2 := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h2
  have : 0 < (Complex.normSq b)⁻¹ := inv_pos.mpr (Complex.normSq_pos.mpr hb)
  linarith
