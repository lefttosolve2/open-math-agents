import OMAStatements.S_mo_354819
import Mathlib

-- Problem mo-354819: the claim that every coefficient of every A_n(q) lies in {-1, 0, 1, 2} is false.
-- Upstream: statements/mo-354819.lean (declaration OMA.S_mo_354819.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
--
-- Counterexample: n = 1. The only partition is (1), with a = (1), so
-- A_1(q) = (q^2 - 1)(q - 1)/(q + 1) = (q - 1)^2 = 1 - 2q + q^2, whose coefficient of q is -2.
-- (The formula fails beyond this edge case too: the coefficient of q^6 in A_6(q) is -2, and the
-- middle coefficients of A_15(q) and A_28(q) are -2 as well.)

open Polynomial OMA.S_mo_354819

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354819.main) := by
  intro h
  have hne : (X + 1 : ℚ[X]) ≠ 0 := by
    simpa using X_add_C_ne_zero (1 : ℚ)
  have hf : OMA.S_mo_354819.factor 1 = (X - 1) ^ 2 := by
    unfold OMA.S_mo_354819.factor
    have : (X ^ (2 * 1) - 1) * (X - 1) = (X + 1) * (X - 1 : ℚ[X]) ^ 2 := by ring
    rw [this, mul_div_cancel_left₀ _ hne]
  have hA : A 1 = (X - 1) ^ 2 := by
    unfold A
    rw [Fintype.sum_unique]
    have hp : (default : Nat.Partition 1).parts = {1} := rfl
    unfold term
    rw [hp]
    simp [gaps, hf]
  have h1 := h 1 1
  rw [hA] at h1
  have hc : ((X - 1 : ℚ[X]) ^ 2).coeff 1 = -2 := by
    have : (X - 1 : ℚ[X]) ^ 2 = X ^ 2 - C 2 * X + 1 := by
      simp only [map_ofNat]; ring
    rw [this]
    simp [coeff_one, coeff_X_pow]
  rw [hc] at h1
  norm_num at h1
