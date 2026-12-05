import OMAStatements.S_mse_1903307
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1903307.main := by
  intro a n k hk h
  have h1 : Nat.Coprime (a ^ k) n := by
    have := Nat.ModEq.gcd_eq h
    simpa [Nat.Coprime] using this
  exact (Nat.coprime_pow_left_iff hk a n).mp h1
