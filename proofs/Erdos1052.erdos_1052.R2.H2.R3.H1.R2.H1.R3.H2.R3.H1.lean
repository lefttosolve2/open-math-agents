import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R3.H1

Credit: @DPS0340
-/

namespace W25P_Erdos1052_R2H2R3H1R2H1R3H2R3H1

open scoped BigOperators

private lemma sq_not_dvd_rhs (a c : ℕ) (S : Finset ℕ) (ha : 0 < a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) (l : ℕ) (hlS : l ∈ S) :
    ¬ l * l ∣ (2 * (2 ^ a * c)) * ∏ q ∈ S, q := by
  have hl := (hS l hlS).1
  have hl2 : l ≠ 2 := by
    rintro rfl
    exact (hS 2 hlS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hsplit : ∏ q ∈ S, q = l * ∏ q ∈ S.erase l, q :=
    (Finset.mul_prod_erase S (fun q => q) hlS).symm
  rw [hsplit]
  intro h
  have h1 : l * l ∣ l * (2 * (2 ^ a * c) * ∏ q ∈ S.erase l, q) := by
    rw [show l * (2 * (2 ^ a * c) * ∏ q ∈ S.erase l, q) =
      2 * (2 ^ a * c) * (l * ∏ q ∈ S.erase l, q) by ring]
    exact h
  have h' : l ∣ 2 * (2 ^ a * c) * ∏ q ∈ S.erase l, q :=
    (Nat.mul_dvd_mul_iff_left hl.pos).mp h1
  rcases hl.dvd_mul.mp h' with h2b | hrest
  · rcases hl.dvd_mul.mp h2b with h2 | hb
    · exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h2)
    · exact (hS l hlS).2 hb
  · obtain ⟨q, hq, hlq⟩ := (hl.prime.dvd_finsetProd_iff _).mp hrest
    have hqS := Finset.mem_of_mem_erase hq
    have hne := Finset.ne_of_mem_erase hq
    exact hne ((Nat.prime_dvd_prime_iff_eq hl (hS q hqS).1).mp hlq).symm

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R3.H1 := by
  intro a c S b u ha hS hbal p hpS l hl hl_ord
  dsimp only [b, u] at hbal hS
  have hl_dvd_p1 : l ∣ 1 + p := hl_ord.trans (Nat.ordCompl_dvd (1 + p) 2)
  have hl2 : l ≠ 2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (by positivity : 1 + p ≠ 0) hl_ord
  have hl_rhs : l ∣ (2 * (2 ^ a * c)) * ∏ q ∈ S, q := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right (hl_dvd_p1.trans (Finset.dvd_prod_of_mem (fun q => 1 + q) hpS)) _
  rcases hl.dvd_mul.mp hl_rhs with h2b | hSprod
  · rcases hl.dvd_mul.mp h2b with h2 | h2ac
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h2) hl2
    · rcases hl.dvd_mul.mp h2ac with h2a | hc
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h2a)) hl2
      · left; exact hc
  · right
    obtain ⟨q, hqS, hlq⟩ := (hl.prime.dvd_finsetProd_iff _).mp hSprod
    have hl_eq_q : l = q := (Nat.prime_dvd_prime_iff_eq hl (hS q hqS).1).mp hlq
    have hlS : l ∈ S := hl_eq_q ▸ hqS
    refine ⟨hlS, fun hsq => sq_not_dvd_rhs a c S ha hS l hlS ?_⟩
    rw [← hbal, ← sq]
    exact dvd_mul_of_dvd_right (hsq.trans (Finset.dvd_prod_of_mem (fun r => 1 + r) hpS)) _

end W25P_Erdos1052_R2H2R3H1R2H1R3H2R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R3.H1 :=
  W25P_Erdos1052_R2H2R3H1R2H1R3H2R3H1.sol
