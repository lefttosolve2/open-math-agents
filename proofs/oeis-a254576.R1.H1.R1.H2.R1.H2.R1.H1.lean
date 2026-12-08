import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction
-- oeis-a254576.R1.H1.R1.H2.R1.H2.R1
-- Credit: @nunukim
-- n = p - 2 is squarefree with at most 96 prime factors, all ≥ 7, so
-- φ(n)/n ≥ ∏ over the 96 primes in [7, 523] of (1 - 1/q) > 16808 / (3 * 16807), and n ≥ 7^5 = 16807
-- gives 3 φ(n) > n + 1 = p - 1.

namespace OMA.A254576H1

open Finset

def L : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
  193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
  307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
  523]

def B : Finset ℕ := L.toFinset

lemma nd : L.Nodup := by decide +kernel

lemma num : 16808 * L.prod < 3 * 16807 * (L.map (· - 1)).prod := by decide +kernel

lemma B_card : B.card = 96 := by decide +kernel

lemma B_bd : ∀ q ∈ B, 7 ≤ q ∧ q ≤ 523 := by decide +kernel

lemma B_all : ∀ q < 541, 7 ≤ q → q ∉ B → ¬ q.Prime := by decide +kernel

lemma B_num : 16808 * ∏ q ∈ B, q < 3 * 16807 * ∏ q ∈ B, (q - 1) := by
  have h1 : ∏ q ∈ B, q = L.prod := by
    rw [B, List.prod_toFinset _ nd, List.map_id']
  have h2 : ∏ q ∈ B, (q - 1) = (L.map (· - 1)).prod := by
    rw [B, List.prod_toFinset _ nd]
  rw [h1, h2]; exact num

lemma gen (S : Finset ℕ) (h7 : ∀ q ∈ S, 7 ≤ q)
    (hn : 16808 * ∏ q ∈ S, q < 3 * 16807 * ∏ q ∈ S, (q - 1)) :
    (16808 : ℚ) / (3 * 16807) < ∏ q ∈ S, (1 - (q : ℚ)⁻¹) := by
  have h : ∏ q ∈ S, (1 - (q : ℚ)⁻¹) = ((∏ q ∈ S, (q - 1) : ℕ) : ℚ) / ((∏ q ∈ S, q : ℕ) : ℚ) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have h7 := h7 q hq
    have : (q : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  have hpos : (0 : ℚ) < ((∏ q ∈ S, q : ℕ) : ℚ) :=
    Nat.cast_pos.2 (Finset.prod_pos fun q hq => by have := h7 q hq; omega)
  rw [h, div_lt_div_iff₀ (by norm_num) hpos]
  have hn' : 16808 * ∏ q ∈ S, q < (∏ q ∈ S, (q - 1)) * (3 * 16807) := by linarith
  exact_mod_cast hn'

lemma B_prod : (16808 : ℚ) / (3 * 16807) < ∏ q ∈ B, (1 - (q : ℚ)⁻¹) :=
  gen B (fun q hq => (B_bd q hq).1) B_num

lemma key (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 7 ≤ q) (hc : T.card ≤ 96) :
    ∏ q ∈ B, (1 - (q : ℚ)⁻¹) ≤ ∏ q ∈ T, (1 - (q : ℚ)⁻¹) := by
  have g0 : ∀ q : ℕ, 7 ≤ q → (0 : ℚ) ≤ 1 - (q : ℚ)⁻¹ := fun q hq => by
    have : (q : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
    linarith
  have hB : ∏ q ∈ B \ T, (1 - (q : ℚ)⁻¹) ≤ (1 - (541 : ℚ)⁻¹) ^ (B \ T).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun q hq => g0 q (B_bd q (mem_sdiff.1 hq).1).1) fun q hq => ?_
    have h := B_bd q (mem_sdiff.1 hq).1
    have : (541 : ℚ)⁻¹ ≤ (q : ℚ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : q ≤ 541))
    linarith
  have hTB : (1 - (541 : ℚ)⁻¹) ^ (T \ B).card ≤ ∏ q ∈ T \ B, (1 - (q : ℚ)⁻¹) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) fun q hq => ?_
    obtain ⟨hqT, hqB⟩ := mem_sdiff.1 hq
    have h541 : 541 ≤ q := by
      by_contra hlt
      exact B_all q (by omega) (hT q hqT).2 hqB (hT q hqT).1
    have : (q : ℚ)⁻¹ ≤ (541 : ℚ)⁻¹ :=
      inv_anti₀ (by norm_num) (by exact_mod_cast h541)
    linarith
  have hcard : (T \ B).card ≤ (B \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T B
    have h2 := Finset.card_sdiff_add_card_inter B T
    rw [Finset.inter_comm] at h2
    have := B_card
    omega
  have hpow : (1 - (541 : ℚ)⁻¹) ^ (B \ T).card ≤ (1 - (541 : ℚ)⁻¹) ^ (T \ B).card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
  have hI : (0 : ℚ) ≤ ∏ q ∈ B ∩ T, (1 - (q : ℚ)⁻¹) :=
    Finset.prod_nonneg fun q hq => g0 q (B_bd q (mem_inter.1 hq).1).1
  rw [← Finset.prod_inter_mul_prod_sdiff B T, ← Finset.prod_inter_mul_prod_sdiff T B,
    Finset.inter_comm T B]
  exact mul_le_mul_of_nonneg_left (hB.trans (hpow.trans hTB)) hI

theorem main : ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
    5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → ¬ 5 ∣ p - 2 →
    (p - 2).primeFactors.card ≤ 96 → p - 1 ≠ Nat.totient (p - 2) * 3 := by
  intro p hp hs h3 h5c h96 h5 hc heq
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
  rw [Nat.add_sub_cancel] at hs h3 h5c h5 hc heq
  have hn0 : n ≠ 0 := hs.ne_zero
  have hT : ∀ q ∈ n.primeFactors, q.Prime ∧ 7 ≤ q := fun q hq => by
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    refine ⟨hqp, ?_⟩
    by_contra hlt
    have hq7 : q < 7 := by omega
    have h2 := hqp.two_le
    interval_cases q
    · omega
    · exact h3 hqd
    · exact absurd hqp (by norm_num)
    · exact h5 hqd
    · exact absurd hqp (by norm_num)
  have hbig : 16807 ≤ n := by
    have h1 : 7 ^ n.primeFactors.card ≤ ∏ q ∈ n.primeFactors, q := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' fun q hq => (hT q hq).2
    rw [Nat.prod_primeFactors_of_squarefree hs] at h1
    have h2 : 7 ^ 5 ≤ 7 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) h5c
    omega
  have hphi := Nat.totient_eq_mul_prod_factors n
  have hk := (B_prod.trans_le (key _ hT hc))
  have hnq : (16807 : ℚ) ≤ n := by exact_mod_cast hbig
  have hlt : ((n : ℚ) + 1) < 3 * (n.totient : ℚ) := by
    rw [hphi]
    have h1 : (n : ℚ) * (16808 / (3 * 16807)) < n * ∏ q ∈ n.primeFactors, (1 - (q : ℚ)⁻¹) :=
      mul_lt_mul_of_pos_left hk (by linarith)
    linarith
  have : n + 1 < 3 * n.totient := by exact_mod_cast hlt
  omega

end OMA.A254576H1

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1.H1 := OMA.A254576H1.main
