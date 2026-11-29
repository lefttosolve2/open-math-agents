import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R2.H2.R3.H1
-- Credit: @Lexovian

private lemma odd_finset_prod (S : Finset ℕ) (h : ∀ p ∈ S, Odd p) : Odd (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => exact odd_one
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self q T)).mul
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R3.H1 := by
  intro c hc _ a S
  dsimp only
  intro ha5 hS hbal
  have hmem_odd : ∀ p ∈ S, Odd p := by
    intro p hp
    obtain ⟨hpp, hpnd⟩ := hS p hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hpnd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    exact hpp.eq_two_or_odd'.resolve_left hp2
  have hdvd_prod : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    calc 2 ^ S.card = ∏ _p ∈ S, 2 := by rw [Finset.prod_const]
      _ ∣ ∏ p ∈ S, (1 + p) := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        exact even_iff_two_dvd.1 (Odd.add_odd odd_one (hmem_odd p hp))
  have hdvd_rhs : 2 ^ S.card ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right hdvd_prod _
  have hodd_rhs : Odd (c * ∏ p ∈ S, p) := hc.mul (odd_finset_prod S hmem_odd)
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ p ∈ S, p) := by
    apply Nat.Coprime.pow_left
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 =>
      Nat.not_even_iff_odd.mpr hodd_rhs (even_iff_two_dvd.mpr h2))
  have hdvd_pow : 2 ^ S.card ∣ 2 ^ (a + 1) := by
    apply hcop.dvd_of_dvd_mul_left
    have heq : (c * ∏ p ∈ S, p) * 2 ^ (a + 1) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by ring
    rw [heq]
    exact hdvd_rhs
  by_contra hlt
  have hgt : a + 1 < S.card := by omega
  have hpow_lt : 2 ^ (a + 1) < 2 ^ S.card := Nat.pow_lt_pow_right (by norm_num) hgt
  have hpow_le : 2 ^ S.card ≤ 2 ^ (a + 1) := Nat.le_of_dvd (by positivity) hdvd_pow
  omega
