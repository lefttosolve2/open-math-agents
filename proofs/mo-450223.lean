import OMAStatements.S_mo_450223
import Mathlib

-- Problem: How many elliptic curves over a finite field have a square discriminant?
-- Upstream: formal-conjectures statements/mo-450223.lean:0 (declaration OMA.S_mo_450223.main)
-- Credit: @rongou (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/- The unit group has order `q - 1`, divisible by `3`, so by Cauchy it has an element `ω` of order
`3`. Then `ω² + ω + 1 = 0`, hence `(2ω + 1)² = -3` and `(12 (2ω + 1))² = -432`. -/
theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ h
  classical
  have h3 : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card 3 h3
  have h1 : (ω : F) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hω, pow_orderOf_eq_one, Units.val_one]
  have hne : (ω : F) ≠ 1 := by
    intro h'
    have e : ω = 1 := Units.ext h'
    rw [e, orderOf_one] at hω
    omega
  have hq : (ω : F) ^ 2 + ω + 1 = 0 := by
    have e : ((ω : F) - 1) * ((ω : F) ^ 2 + ω + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp e with e | e
    · exact absurd (sub_eq_zero.mp e) hne
    · exact e
  exact ⟨12 * (2 * (ω : F) + 1), by linear_combination (-576 : F) * hq⟩
