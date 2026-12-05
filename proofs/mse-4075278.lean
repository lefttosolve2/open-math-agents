import OMAStatements.S_mse_4075278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4075278.main := by
  intro G _ N _ h g hg
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  refine orderOf_eq_prime ?_ hg
  rw [← QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (h x)
