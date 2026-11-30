import OMAStatements.S_mo_216280
import Mathlib.Tactic

-- Problem: sphere-like smooth Fano polygons (MathOverflow 216280)
-- Credit: @yhay81
-- Feet at t = 1/2, 2/5, 3/5; on the line through (1,2), (0,1) the foot is at s = 3/2.

open OMA.S_mo_216280

theorem OMA.solution : type_of% @OMA.S_mo_216280.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩
    simp only [normSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    nlinarith [sq_nonneg (s - 1/2)]
  · refine ⟨2/5, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩
    simp only [normSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    nlinarith [sq_nonneg (s - 2/5)]
  · refine ⟨3/5, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩
    simp only [normSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    nlinarith [sq_nonneg (s - 3/5)]
  · rintro ⟨t, ⟨h0, h1⟩, h⟩
    have := h (3/2)
    simp only [normSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] at this
    nlinarith
  · refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.det_fin_two]
  · refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.det_fin_two]
