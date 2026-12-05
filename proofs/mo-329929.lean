import OMAStatements.S_mo_329929
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_329929.main := fun M hM => ⟨fun x _ => (M + 1) * x, by simp, fun x y =>
  ⟨by simpa using (hasDerivAt_id' x).const_mul (M + 1), hasDerivAt_const y _, by ring⟩, by
    rw [intervalIntegral.integral_const, abs_of_nonneg (by linarith)]
    simp⟩
