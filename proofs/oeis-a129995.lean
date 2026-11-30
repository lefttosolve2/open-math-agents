import OMAStatements.S_oeis_a129995
import Mathlib

open OMA.S_oeis_a129995 in
theorem OMA.solution : type_of% @OMA.S_oeis_a129995.main := by
  intro n
  obtain ⟨c, hc⟩ : 24 ∣ numerator n := by
    rw [← ZMod.natCast_eq_zero_iff, numerator]
    push_cast
    generalize (n : ZMod 24) = x
    revert x; decide
  exact ⟨c, by simp [a, hc, Nat.factorial]⟩
