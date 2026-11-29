import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H1_R1.H1 := by
  intro c a S hc ha hS heq
  have hodd_c : ¬ 2 ∣ c := by
    rcases hc with ⟨k, rfl⟩
    omega
  have hc_pos : 0 < c := by
    by_contra h0
    have : c = 0 := by omega
    subst this; exact hodd_c (by simp)
  have h2a_pos : 0 < 2 ^ a := pow_pos (by norm_num) a
  have hS_odd : ∀ p ∈ S, p ≠ 2 := by
    intro p hp h2
    subst h2
    have h2dvd : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
    exact (hS 2 hp).2 h2dvd
  have h2pow_dvd : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    have h1 : ∏ _p ∈ S, 2 ∣ ∏ p ∈ S, (1 + p) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hpr := (hS p hp).1
      obtain ⟨k, hk⟩ := hpr.odd_of_ne_two (hS_odd p hp)
      exact ⟨k + 1, by omega⟩
    simpa [Finset.prod_const] using h1
  have h2pow_rhs : 2 ^ S.card ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← heq]
    exact dvd_mul_of_dvd_right h2pow_dvd _
  have hprod_odd : ¬ 2 ∣ c * ∏ p ∈ S, p := by
    intro h2
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2 with h2c | h2p
    · exact hodd_c h2c
    · obtain ⟨p, hpS, h2p'⟩ := (Nat.Prime.prime Nat.prime_two).dvd_finset_prod_iff _ |>.mp h2p
      have hpr := (hS p hpS).1
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2p'
      exact hS_odd p hpS this.symm
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ p ∈ S, p) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hprod_odd).pow_left S.card
  have hrhs_eq : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    rw [pow_succ']; ring
  rw [hrhs_eq] at h2pow_rhs
  have hdvd_pow : 2 ^ S.card ∣ 2 ^ (a + 1) :=
    hcop.dvd_of_dvd_mul_right h2pow_rhs
  have hle : 2 ^ S.card ≤ 2 ^ (a + 1) := Nat.le_of_dvd (by positivity) hdvd_pow
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
