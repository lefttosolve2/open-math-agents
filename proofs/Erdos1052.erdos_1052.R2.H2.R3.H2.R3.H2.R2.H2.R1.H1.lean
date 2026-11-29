import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1
import Mathlib

namespace E1052P56665H1
open Finset
open scoped BigOperators Classical

lemma odd_prod_finset {S : Finset ℕ} (h : ∀ x ∈ S, Odd x) : Odd (∏ x ∈ S, x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

lemma chain_antitone {f : ℕ → ℕ} {L : ℕ} (hmono : ∀ i < L, f (i + 1) < f i) :
    ∀ {i j : ℕ}, i < j → j ≤ L → f j < f i := by
  intro i j hij hjL
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · exact hmono i (by omega)
    · exact (hmono k (by omega)).trans (ih hlt (by omega))

theorem h1_sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1.H1 := by
  intro c a L S f hc _ha hpS hbal hf h32 hmono
  classical
  let b := 2 ^ a * c
  have hc_pos : 0 < c := hc.pos
  have hb_ne : b ≠ 0 := by dsimp [b]; positivity
  have hc_sub_b : c.primeFactors ⊆ b.primeFactors := by
    intro p hp
    obtain ⟨hpp, hpc, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, dvd_mul_of_dvd_right hpc (2 ^ a), hb_ne⟩
  have h2_c : 2 ^ c.primeFactors.card ∣
      ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p) := by
    have hev : ∀ p ∈ c.primeFactors, 2 ∣ 1 + p ^ b.factorization p := by
      intro p hp
      have hpc : p ∣ c := Nat.dvd_of_mem_primeFactors hp
      have hpo : Odd p := hc.of_dvd_nat hpc
      rw [add_comm, ← even_iff_two_dvd]
      exact hpo.pow.add_one
    have h1 : 2 ^ c.primeFactors.card ∣ ∏ p ∈ c.primeFactors, (1 + p ^ b.factorization p) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ hev
    exact h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ hc_sub_b)
  let Cset : Finset ℕ := (Finset.range L).image f
  have hf_inj : Set.InjOn f (Finset.range L : Set ℕ) := by
    intro i hi j hj hij
    have hiL : i < L := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hjL : j < L := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (chain_antitone hmono hlt hjL.le).ne'
    · rfl
    · exact absurd hij (chain_antitone hmono hgt hiL.le).ne
  have hC_card : Cset.card = L := by
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_range]
  have hC_sub : Cset ⊆ S := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact hf i (Finset.mem_range.mp hi).le
  have h32_C : (2 ^ 5) ^ Cset.card ∣ ∏ p ∈ Cset, (1 + p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    simpa using h32 i (Finset.mem_range.mp hi)
  have h2_rest : 2 ^ (S \ Cset).card ∣ ∏ p ∈ S \ Cset, (1 + p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hp_mem : p ∈ S := (Finset.mem_sdiff.mp hp).1
    obtain ⟨hpp, hp3⟩ := hpS p hp_mem
    have hpo : Odd p := hpp.odd_of_ne_two (by omega)
    rw [add_comm, ← even_iff_two_dvd]
    exact hpo.add_one
  have hS_prod : (∏ p ∈ S, (1 + p)) = (∏ p ∈ Cset, (1 + p)) * (∏ p ∈ S \ Cset, (1 + p)) := by
    rw [mul_comm, Finset.prod_sdiff hC_sub]
  have h2_S : 2 ^ (4 * L + S.card) ∣ ∏ p ∈ S, (1 + p) := by
    have hsdiff : (S \ Cset).card + Cset.card = S.card :=
      Finset.card_sdiff_add_card_eq_card hC_sub
    have hexp : 4 * L + S.card = 5 * Cset.card + (S \ Cset).card := by omega
    rw [hexp, pow_add, pow_mul, hS_prod]
    exact mul_dvd_mul h32_C h2_rest
  let K := 4 * L + S.card + c.primeFactors.card
  have hdvd_lhs : 2 ^ K ∣
      (∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)) * (∏ p ∈ S, (1 + p)) := by
    have hexp : K = c.primeFactors.card + (4 * L + S.card) := by dsimp [K]; omega
    rw [hexp, pow_add]
    exact mul_dvd_mul h2_c h2_S
  have hdvd_rhs : 2 ^ K ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    dsimp [b] at hdvd_lhs
    rw [hbal] at hdvd_lhs
    have hring : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      rw [pow_succ]
      ring
    rwa [hring] at hdvd_lhs
  have hodd_S : Odd (∏ p ∈ S, p) := by
    refine odd_prod_finset fun p hp => ?_
    obtain ⟨hpp, hp3⟩ := hpS p hp
    exact hpp.odd_of_ne_two (by omega)
  have hcop : (2 ^ K).Coprime (c * ∏ p ∈ S, p) :=
    (Nat.coprime_two_left.mpr (hc.mul hodd_S)).pow_left K
  have hdvd_pow : 2 ^ K ∣ 2 ^ (a + 1) := hcop.dvd_of_dvd_mul_right hdvd_rhs
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd_pow

end E1052P56665H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1.H1 := E1052P56665H1.h1_sol
