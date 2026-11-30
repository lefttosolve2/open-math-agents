import OMAStatements.S_mo_450223
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.LinearCombination

-- Problem: -432 is a square in 𝔽_q when q ≡ 1 mod 3 (MathOverflow 450223)
-- Upstream: formal-conjectures statements/mo-450223.lean (declaration OMA.S_mo_450223.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- 3 divides |𝔽_q^×| = q - 1, so Cauchy gives ω of order 3; then ω^2 + ω + 1 = 0 and
-- -432 = (12 (2ω + 1))^2.

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ hq
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    omega
  obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card 3 hcard
  have h3 : (ω : F) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hω, pow_orderOf_eq_one, Units.val_one]
  have h1 : (ω : F) ≠ 1 := by
    intro h
    have : ω = 1 := Units.ext h
    rw [this, orderOf_one] at hω
    omega
  have hq2 : (ω : F) ^ 2 + (ω : F) + 1 = 0 := by
    have e : ((ω : F) - 1) * ((ω : F) ^ 2 + (ω : F) + 1) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.1 e with h | h
    · exact absurd (sub_eq_zero.1 h) h1
    · exact h
  exact ⟨12 * (2 * (ω : F) + 1), by linear_combination (-576 : F) * hq2⟩
