import OMAStatements.S_mo_25494
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_25494.main := by
  intro a b u du f hu hdu hf ha hb
  refine ⟨?_, fun c x => (hu x).add_const c⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdu x) hf.neg
  have h2 : (∫ x in a..b, -f x) = -∫ x in a..b, f x := intervalIntegral.integral_neg
  have h3 : (∫ x in a..b, -f x) = du b - du a := h
  rw [h2, ha, hb, sub_zero] at h3
  exact neg_eq_zero.mp h3
