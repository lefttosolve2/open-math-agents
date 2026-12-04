import OMAStatements.S_mo_320124
import Mathlib.Tactic

open OMA.S_mo_320124

theorem OMA.solution : type_of% @OMA.S_mo_320124.main := by
  refine ⟨3, by decide, ?_⟩
  suffices reps 3 = {(1, 1, 1)} by simp [this]
  ext ⟨a, b, c⟩
  simp only [reps, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hab, hbc, eqn⟩
    by_cases hc : 2 ≤ c
    · have := Nat.pow_le_pow_left hc 3
      omega
    · omega
  · rintro ⟨rfl, rfl, rfl⟩
    decide
