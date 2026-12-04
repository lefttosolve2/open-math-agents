import OMAStatements.S_mo_406510
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_406510.main := by
  intro _ μ hμ
  have h1 : ∀ U : Matrix.unitaryGroup (Fin 1) ℂ,
      ‖Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    intro U
    have hU : star (U : Matrix (Fin 1) (Fin 1) ℂ) * (U : Matrix (Fin 1) (Fin 1) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    have h00 := congr_fun (congr_fun hU 0) 0
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h00
    have htr : Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ) = (U : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
      simp [Matrix.trace]
    rw [htr]
    have hnsq : ‖(U : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ ^ 2 = 1 := by
      have hmul := Complex.conj_mul' ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0)
      rw [Complex.star_def] at h00
      rw [h00] at hmul
      exact_mod_cast hmul.symm
    nlinarith [norm_nonneg ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0)]
  simp_rw [h1]
  simp [MeasureTheory.integral_const]
