import OMAStatements.S_mo_25494
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_25494.main := by
  intro a b u du f hu hdu hf ha hb
  constructor
  · by_cases hab : a ≤ b
    · have hcont : ContinuousOn du (Icc a b) := by
        intro x hx
        exact (hdu x).differentiableAt.continuousAt.continuousWithinAt
      have hderiv : ∀ x ∈ Ioo a b, HasDerivAt du (-f x) x := fun x hx => hdu x
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
          (by convert hf.neg using 1 <;> rfl)
      have hi' : (∫ x in a..b, (-f x)) = 0 := by simpa [ha, hb] using hi
      simpa using (neg_eq_zero.mp (by simpa using hi'))
    · have hba : b ≤ a := le_of_not_ge hab
      rw [intervalIntegral.integral_symm]
      have hcont : ContinuousOn du (Icc b a) := by
        intro x hx
        exact (hdu x).differentiableAt.continuousAt.continuousWithinAt
      have hderiv : ∀ x ∈ Ioo b a, HasDerivAt du (-f x) x := fun x hx => hdu x
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hba hcont hderiv
          (by convert hf.symm.neg using 1 <;> rfl)
      have hi' : (∫ x in b..a, (-f x)) = 0 := by simpa [ha, hb] using hi
      simpa using (neg_eq_zero.mp (by simpa using hi'))
  · intro c x
    convert (hu x).add_const c using 1 <;> simp
