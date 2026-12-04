import OMAStatements.S_mo_363035
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Complex ContinuousAlternatingMap
open scoped ContDiff

private noncomputable def wave (z : ℂ) : ℂ :=
  (Real.sin (z.re * z.im) : ℝ)

private lemma wave_smooth : ContDiff ℝ ∞ wave :=
  ofRealCLM.contDiff.comp (reCLM.contDiff.mul imCLM.contDiff).sin

private lemma wave_vertical (t : ℝ) : fderiv ℝ wave (t : ℂ) I = (t : ℂ) := by
  have hr : HasFDerivAt re reCLM (t : ℂ) := reCLM.hasFDerivAt
  have hi : HasFDerivAt im imCLM (t : ℂ) := imCLM.hasFDerivAt
  have hd := ofRealCLM.hasFDerivAt.comp (t : ℂ) (hr.mul hi).sin
  rw [show fderiv ℝ wave (t : ℂ) = _ from hd.fderiv]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363035.main) := by
  intro h
  let α := fun z : ℂ ↦ constOfIsEmpty ℝ ℂ (Fin 0) (wave z)
  have hs : ContDiff ℝ ∞ α :=
    (constOfIsEmptyLIE ℝ ℂ ℂ (Fin 0)).toContinuousLinearEquiv.contDiff.comp wave_smooth
  have hb : ∀ z, ‖α z‖ ≤ 1 := by
    intro z
    simpa only [α, norm_constOfIsEmpty, wave, Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one (z.re * z.im)
  obtain ⟨C, hC⟩ := h ℂ 0 α hs ⟨1, hb⟩
  let t := C + 1
  have hnorm : ‖fderiv ℝ wave (t : ℂ)‖ ≤ C := by
    simpa [α, extDeriv_constOfIsEmpty] using hC (t : ℂ)
  have heval := (fderiv ℝ wave (t : ℂ)).le_opNorm I
  rw [wave_vertical] at heval
  simp [Real.norm_eq_abs] at heval
  linarith [le_abs_self t]
