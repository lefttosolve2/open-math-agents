import OMAStatements.S_mo_450223
import Mathlib

-- Problem: mo-450223, -432 is a square in every finite field with q = 1 mod 3 elements
-- Upstream: formal-conjectures statements/mo-450223.lean:0 (declaration OMA.S_mo_450223.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: 3 divides q - 1, so there is w of order 3; w^2 + w + 1 = 0 and (12 (2w + 1))^2 = -432.

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ hq
  classical
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have h3 : 3 ∣ Fintype.card Fˣ := by
    rw [hcard]
    omega
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card 3 h3
  have h1 : (ω : F) ^ 3 = 1 := by
    have h := pow_orderOf_eq_one ω
    rw [hω] at h
    have h' := congrArg Units.val h
    simpa using h'
  have hne : (ω : F) ≠ 1 := by
    intro h
    have h' : ω = 1 := Units.ext h
    rw [h', orderOf_one] at hω
    norm_num at hω
  have h2 : (ω : F) ^ 2 + ω + 1 = 0 := by
    have h : ((ω : F) - 1) * ((ω : F) ^ 2 + ω + 1) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  refine ⟨12 * (2 * (ω : F) + 1), ?_⟩
  linear_combination (-576 : F) * h2
