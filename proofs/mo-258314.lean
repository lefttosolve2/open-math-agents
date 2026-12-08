import OMAStatements.S_mo_258314
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258314.main) := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h0 := h 2 (0 : PadicComplex 2) isAlgebraic_zero (by simp)
  have hs : (∑' n : ℕ, (0 : PadicComplex 2) ^ (2 ^ n)) = 0 := by
    have : (fun n : ℕ => (0 : PadicComplex 2) ^ (2 ^ n)) = fun _ => 0 := by
      funext n
      exact zero_pow (pow_ne_zero n two_ne_zero)
    rw [this, tsum_zero]
  rw [hs] at h0
  exact h0 isAlgebraic_zero
