import OMAStatements.S_mse_2068535
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2068535.main := by
  intro p hp h3
  haveI := Fact.mk hp
  have hw := ZMod.wilsons_lemma (p := p)
  have e : Nat.factorial (p - 1) = (p - 1) * ((p - 2) * Nat.factorial (p - 3)) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
    simp only [show k + 3 - 1 = k + 1 + 1 by omega, show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega, Nat.factorial_succ]
  rw [e] at hw
  push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 2 ≤ p), ZMod.natCast_self] at hw
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  linear_combination hw
