import OMAStatements.S_arxiv_2503_00991
import Mathlib

open OMA.S_arxiv_2503_00991

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_00991.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β u vx vy
    ext <;>
    simp only [advect, rotate, perpendicular, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, Real.cos_add, Real.sin_add,
      Real.cos_sub, Real.sin_sub] <;>
    ring_nf <;>
    nlinarith [Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq β]
  · intro α β ux uy v
    ext <;>
    simp only [divergence, rotate, perpendicular, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, Real.cos_add, Real.sin_add,
      Real.cos_sub, Real.sin_sub] <;>
    ring_nf <;>
    nlinarith [Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq β]
  · intro α z d dp vz hd hdp
    have hV : verticalVelocity (fun t => Real.cos α * d t - Real.sin α * dp t) z
        = Real.cos α * verticalVelocity d z - Real.sin α * verticalVelocity dp z := by
      unfold verticalVelocity
      rw [intervalIntegral.integral_sub (hd.const_mul _) (hdp.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [hV]
    ext <;>
    simp only [rotate, perpendicular, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, Real.cos_neg, Real.sin_neg] <;>
    ring
