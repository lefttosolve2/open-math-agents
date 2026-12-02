import OMAStatements.S_mo_154939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_154939.main := by
  constructor
  · intro k hk σ c₁ c₂ hσ h₁ h₂ h
    have hs : σ.sign = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, hσ, Multiset.sum_replicate, Multiset.card_replicate,
        smul_eq_mul]
      have ho : Odd (k * 2 + k) := by
        obtain ⟨j, hj⟩ := hk
        exact ⟨3 * j + 1, by omega⟩
      exact ho.neg_one_pow
    have hc (c : Equiv.Perm (Fin (2 * k))) (ht : c.cycleType = {2 * k}) : c.sign = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, ht, Multiset.sum_singleton, Multiset.card_singleton]
      exact (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_one_pow
    have he := congrArg Equiv.Perm.sign h
    rw [Equiv.Perm.sign_mul, hc c₁ h₁, hc c₂ h₂, hs] at he
    exact (by decide : (-1 : ℤˣ) * (-1) ≠ -1) he
  · decide +kernel
