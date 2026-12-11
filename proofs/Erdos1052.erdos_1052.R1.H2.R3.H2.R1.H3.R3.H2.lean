import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R3.H2
-- Credit: @dogaozden

namespace OpusE_B
open Finset

theorem two_dvd_one_add_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ 1 + p ^ e := by
  have hodd : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  rcases hodd with ⟨k, hk⟩
  exact ⟨k + 1, by omega⟩

theorem one_le_fact_two {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ (1 + p ^ e).factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd (by positivity) (two_dvd_one_add_pow hp hp2)

theorem card_le_sum_fact_two (P : Finset ℕ) (e : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    P.card ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 2 := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p hp => one_le_fact_two (hP p hp).1 (hP p hp).2

theorem rat_H2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hid : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) = 2) :
    (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) < 2 ∧
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) < 2 ∧
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p := by
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) with hRdef
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) with hSdef
  set A := ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) with hA
  set B := ∏ p ∈ S, (1 + (p : ℚ)⁻¹) with hB
  have hA1 : 1 ≤ A := Finset.one_le_prod fun q _ => by
    have : (0 : ℚ) ≤ ((q : ℚ) ^ n.factorization q)⁻¹ := by positivity
    linarith
  have hB1 : 1 ≤ B := Finset.one_le_prod fun p _ => by
    have : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
    linarith
  have ht : (0 : ℚ) < ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
  have hAB : 1 ≤ A * B := by nlinarith
  have hlt : A * B < 2 := by
    have : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (A * B) = 2 := by rw [← mul_assoc]; exact hid
    nlinarith
  have hBlt : B < 2 := by nlinarith
  refine ⟨hlt, hBlt, ?_⟩
  have hpos : ∀ p ∈ S, (0 : ℚ) < p := fun p hp =>
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hP : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := Finset.prod_pos hpos
  have hfac : (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) = B * ∏ p ∈ S, (p : ℚ) := by
    rw [hB, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have := (hpos p hp).ne'
    push_cast
    rw [add_mul, one_mul, inv_mul_cancel₀ this]
    ring
  have key : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by
    push_cast at hfac ⊢
    rw [hfac]
    nlinarith
  exact_mod_cast key

end OpusE_B

open OpusE_B in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3.H2 := by
  intro n hn0 hid
  have hn : n ≠ 0 := hn0.ne'
  have hne : ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p) ≠ 0 := fun p _ => by positivity
  have key : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2
      = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have rhs : (2 * n).factorization 2 = 1 + n.factorization 2 := by
    rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
  have lower := card_le_sum_fact_two (n.primeFactors.erase 2) (fun p => n.factorization p)
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), Finset.ne_of_mem_erase hp⟩)
  have sub : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  rw [← key, hid, rhs] at sub
  omega

