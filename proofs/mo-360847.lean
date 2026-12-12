import OMAStatements.S_mo_360847
import Mathlib

open OMA.S_mo_360847

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360847.main) := by
  rintro ⟨e⟩
  let a (z : ℂ) : X := ⟨(z, 0), mul_zero z⟩
  let b (z : ℂ) : X := ⟨(0, z), zero_mul z⟩
  have ha : Continuous a := (continuous_id.prodMk continuous_const).subtype_mk _
  have hb : Continuous b := (continuous_const.prodMk continuous_id).subtype_mk _
  have hzero (f : supportedSections) : f = 0 := by
    have h (c : ℂ → X) (hc : Continuous c) (z : ℂ) : f.val (c z) = f.val (c 0) :=
      (f.val.isLocallyConstant.comp_continuous hc).apply_eq_of_preconnectedSpace _ _
    have hz : f.val (b 0) = 0 := (h b hb 1).symm.trans (f.property _ one_ne_zero)
    refine Subtype.ext (LocallyConstant.ext fun x => ?_)
    rcases mul_eq_zero.mp x.property with hx | hx
    · rw [show x = b x.val.2 from Subtype.ext (Prod.ext hx rfl), h b hb]
      exact hz
    · rw [show x = a x.val.1 from Subtype.ext (Prod.ext rfl hx), h a ha]
      exact hz
  have he : LocallyConstant.const Z (1 : ℤ) = 0 := by
    simpa using congrArg e (hzero (e.symm (LocallyConstant.const Z (1 : ℤ))))
  exact one_ne_zero (DFunLike.congr_fun he ⟨a 0, rfl⟩)
