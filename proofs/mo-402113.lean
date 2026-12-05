import OMAStatements.S_mo_402113
import Mathlib
open Set

theorem OMA.solution : type_of% @OMA.S_mo_402113.main := by
  intro E _ _ f p c d N M G H a b hf hc hd vc vd vN vM hG hH
  have hD : DifferentiableAt ℝ (fderiv ℝ f) p := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have calcD (q V : ℝ → E) (g : ℝ → ℝ) (w z : E) (hq : q 0 = p) (vq : HasDerivWithinAt q w (Iic 0) 0) (vV : HasDerivWithinAt V z (Iic 0) 0) (hg : ∀ t ∈ Iic 0, g t = fderiv ℝ f (q t) (V t)) : derivWithin g (Iic 0) 0 = fderiv ℝ f p z + fderiv ℝ (fderiv ℝ f) p w (V 0) := by
    have h := (hq ▸ hD : DifferentiableAt ℝ (fderiv ℝ f) (q 0)).hasFDerivAt.comp_hasDerivWithinAt 0 vq
    have hh := h.clm_apply vV
    have hg' := hh.congr hg (hg 0 (show (0 : ℝ) ∈ Iic 0 from self_mem_Iic))
    simpa [hq, Function.comp_def, add_comm] using hg'.derivWithin (uniqueDiffWithinAt_Iic 0)
  rw [calcD c N G _ _ hc vc vN hG, calcD d M H _ _ hd vd vM hH, (hf.isSymmSndFDerivAt (by norm_num)).eq (M 0) (N 0)]
  ring
