import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R3
import Mathlib

/-!
# Step H1: `S.card ≤ a + 1` from the unitary-perfect identity

Every `p ∈ S` is an odd prime with `¬ p ∣ b`, so `1 + p` is even: the product over `S`
contributes at least one factor `2` per element, i.e. `2 ^ S.card` divides the left side.
The right side is `2 * b = 2 ^ (a + 1) * c` with `c` odd, so its 2-adic valuation is `a + 1`
and `S.card ≤ a + 1`.
-/

open Finset
open scoped BigOperators

namespace OmaOddProd

/-- A product of odd natural numbers is odd. -/
lemma odd_prod_of_odd {s : Finset ℕ} (h : ∀ p ∈ s, Odd p) : Odd (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact (h p (Finset.mem_insert_self p s)).mul
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))

end OmaOddProd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R3.H1 := by
  intro c hc _hcf a S
  dsimp only
  intro _h5 hS hEq
  -- `2` divides `b = 2 ^ a * c` because `a ≥ 5 ≥ 1`
  have h2b : 2 ∣ 2 ^ a * c := by
    have ha : a ≠ 0 := by omega
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 ha) c
  -- every `p ∈ S` is an odd prime, so `2 ∣ 1 + p`
  have h2dvd : ∀ p ∈ S, 2 ∣ 1 + p := by
    intro p hp
    obtain ⟨hpp, hpb⟩ := hS p hp
    have hp2 : p ≠ 2 := by
      intro h
      exact hpb (h ▸ h2b)
    obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
    exact ⟨k + 1, by omega⟩
  have hoddS : Odd (∏ p ∈ S, p) := by
    refine OmaOddProd.odd_prod_of_odd fun p hp => ?_
    have hp2 : p ≠ 2 := by
      intro h
      exact (hS p hp).2 (h ▸ h2b)
    exact (hS p hp).1.odd_of_ne_two hp2
  -- `2 ^ S.card` divides the left side
  have hSprod : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ h2dvd
  have hdvd : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have hstep : 2 ^ S.card ∣
        (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
          (∏ p ∈ S, (1 + p)) :=
      dvd_mul_of_dvd_right hSprod _
    rw [hEq] at hstep
    have hsplit : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) =
        2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      rw [pow_succ]
      ring
    rwa [hsplit] at hstep
  -- the odd cofactor is coprime to `2 ^ S.card`, so it can be cancelled
  have hodd : Odd (c * ∏ p ∈ S, p) := hc.mul hoddS
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ p ∈ S, p) :=
    (Nat.coprime_two_left.mpr hodd).pow_left S.card
  have hdvd2 : 2 ^ S.card ∣ 2 ^ (a + 1) := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rwa [mul_comm] at hdvd
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hdvd2
