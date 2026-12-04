import OMAStatements.S_mo_217830
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_217830.main := by
  intro k A h
  have h1 : A.det = (-A).det := by rw [← Matrix.det_transpose, h]
  rw [Matrix.det_neg, Fintype.card_fin] at h1
  have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [hpow] at h1
  linarith
