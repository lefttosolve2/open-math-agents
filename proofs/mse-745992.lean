import OMAStatements.S_mse_745992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_745992.main := by
  intro p q hp hq hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hne
  have key : ∀ p q : ℕ, p.Prime → 0 < q → p ^ q + q ^ p ≡ p + q [MOD p] := by
    intro p q hp hq
    haveI := Fact.mk hp
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp [ZMod.natCast_self, zero_pow hq.ne', ZMod.pow_card]
  have h1 := key p q hp hq.pos
  have h2 := key q p hq hp.pos
  have h3 : p ^ q + q ^ p = q ^ p + p ^ q := add_comm _ _
  have h4 : p + q = q + p := add_comm _ _
  refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, ?_⟩
  rw [h3, h4]
  exact h2
