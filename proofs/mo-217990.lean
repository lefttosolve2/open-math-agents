import OMAStatements.S_mo_217990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217990.main := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · unfold OMA.S_mo_217990.fluxThreeHalves OMA.S_mo_217990.flux3
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h, if_pos (mul_nonneg h h), Real.sqrt_mul_self h]
    · rw [abs_of_neg h, if_neg (by nlinarith), show -(x * -x) = (-x) * (-x) by ring,
        Real.sqrt_mul_self (by linarith)]
      ring
  · unfold OMA.S_mo_217990.fluxThreeHalves OMA.S_mo_217990.flux3
    rcases le_or_gt 0 y with h | h
    · rw [if_pos h, abs_of_nonneg (Real.sqrt_nonneg y), Real.mul_self_sqrt h]
    · rw [if_neg (by linarith), abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul,
        Real.mul_self_sqrt (by linarith)]
      ring
