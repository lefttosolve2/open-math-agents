import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R2.H1.R1.H1

Credit: @DPS0340
-/

namespace W14P_R2H2R3H2R2H2R2H1R1H1

open Finset

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R1.H1 := by
  intro c hc_odd _hc_sq a S b u ha hS hEq
  have h2dvd_b : 2 ∣ b := by
    dsimp only [b]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hS_odd : ∀ p ∈ S, Odd p := by
    intro p hp
    obtain ⟨hp_prime, hndvd⟩ := hS p hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hndvd h2dvd_b
    exact hp_prime.odd_of_ne_two hp2
  have h2pow_dvd : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
      (odd_one.add_odd (hS_odd p hp)).two_dvd
  have hdvd_rhs : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have hrhs : (2 * b) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      dsimp only [b]; ring
    rw [← hrhs, ← hEq]
    exact dvd_mul_of_dvd_right h2pow_dvd u
  have hprod_odd : Odd (∏ p ∈ S, p) := by
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, Odd p) → Odd (∏ p ∈ T, p) := by
      intro T
      classical
      induction T using Finset.induction with
      | empty => intro _; simp
      | insert x s hx ih =>
        intro h
        rw [Finset.prod_insert hx]
        exact (h x (Finset.mem_insert_self x s)).mul
          (ih fun p hp => h p (Finset.mem_insert_of_mem hp))
    exact haux S hS_odd
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ p ∈ S, p) := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left]
    exact hc_odd.mul hprod_odd
  have h2dvd : 2 ^ S.card ∣ 2 ^ (a + 1) := hcop.dvd_of_dvd_mul_right hdvd_rhs
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2dvd

end W14P_R2H2R3H2R2H2R2H1R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R1.H1 :=
  W14P_R2H2R3H2R2H2R2H1R1H1.sol
