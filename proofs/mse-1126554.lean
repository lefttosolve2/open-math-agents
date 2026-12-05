import OMAStatements.S_mse_1126554
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1126554.main := by
  intro p hp h3
  haveI := Fact.mk hp
  have hw := @ZMod.wilsons_lemma p _
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  rw [show k + 3 - 1 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ] at hw
  rw [show k + 3 - 3 = k by omega]
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast at hw ⊢
  have hk : (k : ZMod (k + 3)) = -3 := by
    have h0 : ((k + 3 : ℕ) : ZMod (k + 3)) = 0 := ZMod.natCast_self _
    push_cast at h0
    linear_combination h0
  rw [hk] at hw
  linear_combination hw
