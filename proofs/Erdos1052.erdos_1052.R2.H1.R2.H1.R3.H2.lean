import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H2

1. From `2 ≤ n.factorization q` for `q ∈ R`, `(∏ q ∈ R, q) ^ 2 = ∏ q ∈ R, q ^ 2 ≤ c`.
2. By `odd_square_tail R 3`, `∏ q ∈ R, (1 + q ^ (-e_q)) ≤ 4 / 3`.
3. Casting the completion balance `u * ∏_S (1 + p) = (2 * b) * ∏_S p` to `ℚ` yields
   `(2 * b) / u = ∏ p ∈ S, (1 + p ^ (-1))`, and since `3 ≤ v_2(n)`, `u / b ≤ (9/8)*(4/3) = 3/2`,
   forcing `(4 / 3 : ℚ) ≤ (2 * b) / u`.

Credit: @DPS0340
-/

namespace ProofR2H1R2H1R3H2

open OMA.R_Erdos1052_erdos_1052_R2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3.H2 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set c := ∏ q ∈ R, q ^ n.factorization q
  set b := 2 ^ n.factorization 2 * c
  set u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
  intro hS4 hRpr hbal
  have hrad : (∏ q ∈ R, q) ^ 2 ≤ c := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod' fun q hq =>
      Nat.pow_le_pow_right (hRpr q hq).1.pos (hRpr q hq).2.2
  have hRterm : ∀ q ∈ R, 1 + ((q : ℚ) ^ n.factorization q)⁻¹ ≤ 1 + ((q : ℚ) ^ 2)⁻¹ := by
    intro q hq
    have hqQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hRpr q hq).1.one_lt.le
    have hqQpos : (0 : ℚ) < (q : ℚ) := by linarith
    have hinv : ((q : ℚ) ^ n.factorization q)⁻¹ ≤ ((q : ℚ) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hqQpos) (pow_le_pow_right₀ hqQ (hRpr q hq).2.2)
    linarith
  have hRtail : (∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹)) ≤ 4 / 3 := by
    have ht := odd_square_tail R 3 (by decide) fun q hq =>
      ⟨(hRpr q hq).2.1, (hRpr q hq).1.odd_of_ne_two (Finset.mem_filter.mp hq).2.1⟩
    norm_num at ht
    exact ht
  have hRle : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 :=
    (Finset.prod_le_prod (fun _ _ => by positivity) hRterm).trans hRtail
  have hu0 : (0 : ℚ) < (u : ℚ) := by
    exact_mod_cast Nat.mul_pos (by positivity : 0 < 1 + 2 ^ n.factorization 2)
      (Finset.prod_pos fun _ _ => by omega)
  have hSprod0 : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hbalQ : (u : ℚ) * (∏ p ∈ S, (1 + (p : ℚ))) = (2 * (b : ℚ)) * (∏ p ∈ S, (p : ℚ)) := by
    have h := congrArg (fun m : ℕ => (m : ℚ)) hbal
    push_cast at h
    exact h
  have hSquot : ∏ p ∈ S, (1 + (p : ℚ)⁻¹) = (∏ p ∈ S, (1 + (p : ℚ))) / (∏ p ∈ S, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (0 : ℚ) < (p : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    field_simp
    ring
  have hratio : (2 * (b : ℚ)) / (u : ℚ) = ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
    rw [hSquot, div_eq_div_iff hu0.ne' hSprod0.ne']
    linarith
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hnpos.ne'
  rw [sum_udiv_eq_prod hn0] at hsum
  have h2dvdS : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    have h1 : ∏ _p ∈ S, (2 : ℕ) ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow
        (n := n.factorization p)
      exact ⟨k + 1, by omega⟩
    simpa [Finset.prod_const] using h1
  have h2pow_2n : 2 ^ S.card ∣ 2 * n := by
    rw [← hsum]
    exact h2dvdS.trans (Finset.prod_dvd_prod_of_subset S n.primeFactors _ (Finset.filter_subset _ _))
  have ha3 : 3 ≤ n.factorization 2 := by
    have hv := (Nat.factorization_le_iff_dvd (by positivity : 2 ^ S.card ≠ 0)
      (by positivity : 2 * n ≠ 0)).mpr h2pow_2n 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hv
    omega
  have hc0 : (0 : ℚ) < (c : ℚ) := by
    exact_mod_cast Finset.prod_pos fun q hq => pow_pos (hRpr q hq).1.pos _
  have hb0 : (0 : ℚ) < (b : ℚ) := by
    dsimp only [b]; push_cast; positivity
  have hRquot : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) =
      (∏ q ∈ R, (1 + (q : ℚ) ^ n.factorization q)) / (c : ℚ) := by
    have hcQ : (c : ℚ) = ∏ q ∈ R, (q : ℚ) ^ n.factorization q := by exact_mod_cast rfl
    rw [hcQ, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (hRpr q hq).1.pos
    field_simp
    ring
  have hub_eq : (u : ℚ) / (b : ℚ) =
      ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
        (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) := by
    rw [hRquot]
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ n.factorization 2 := by positivity
    have huQ : (u : ℚ) = (1 + (2 : ℚ) ^ n.factorization 2) * (∏ q ∈ R, (1 + (q : ℚ) ^ n.factorization q)) := by
      dsimp only [u]; push_cast; rfl
    have hbQ : (b : ℚ) = (2 : ℚ) ^ n.factorization 2 * (c : ℚ) := by
      dsimp only [b]; push_cast; rfl
    rw [huQ, hbQ]
    field_simp
    ring
  have heven : (1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 9 / 8 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 3)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha3)
    norm_num at hinv
    linarith
  have hRnn : 0 ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hub_le : (u : ℚ) / (b : ℚ) ≤ 3 / 2 := by
    rw [hub_eq]
    have hmul := mul_le_mul heven hRle hRnn (by norm_num : (0 : ℚ) ≤ 9 / 8)
    linarith
  have hub_mul : (u : ℚ) ≤ (3 / 2 : ℚ) * (b : ℚ) := (div_le_iff₀ hb0).mp hub_le
  have hrat43 : (4 / 3 : ℚ) ≤ (2 * (b : ℚ)) / (u : ℚ) := by
    rw [le_div_iff₀ hu0]
    linarith
  exact ⟨hrad, hRle, hratio, hrat43⟩

end ProofR2H1R2H1R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3.H2 :=
  ProofR2H1R2H1R3H2.h2
