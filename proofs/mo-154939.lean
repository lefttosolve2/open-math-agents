import OMAStatements.S_mo_154939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_154939.main := by
  constructor
  · intro k hk σ c₁ c₂ hσ h1 h2 h
    have s1 : Equiv.Perm.sign c₁ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, h1]
      have : Odd (2 * k + 1) := ⟨k, rfl⟩
      simpa using this.neg_one_pow
    have s2 : Equiv.Perm.sign c₂ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, h2]
      have : Odd (2 * k + 1) := ⟨k, rfl⟩
      simpa using this.neg_one_pow
    have s3 : Equiv.Perm.sign σ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, hσ]
      have : Odd (k * 2 + k) := by
        rcases hk with ⟨m, rfl⟩
        exact ⟨3 * m + 1, by ring⟩
      simpa using this.neg_one_pow
    have := congrArg Equiv.Perm.sign h
    rw [map_mul, s1, s2, s3] at this
    revert this
    decide
  · decide +kernel
