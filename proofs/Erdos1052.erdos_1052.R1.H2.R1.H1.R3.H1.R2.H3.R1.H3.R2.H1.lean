import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3.R1.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3.R1.H3.R2
-- Credit: @muhuuh (uses prod_eq_two_mul and prod_primeFactors_pow_self from the ancestor reduction
-- Erdos1052.erdos_1052.R1.H2.R1)
-- The first two parts read off p² | n. For the product: split p = 2 off the balance
-- ∏ (1 + p^e) = 2n = 2 · ∏ p^e, so with x = 2^a the odd part satisfies (1 + x) · A = 2x · B and
-- ∏ (1 + 1/p^e) = A / B = 2x / (1 + x), which lies in [4/3, 2) because x ≥ 2.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1_H3_R2.H1 := by
  intro n hn ha S hS
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat ha
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpp, hp2, hsq⟩ := (hS p).mp hp
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
      ⟨hpp, (dvd_pow_self p two_ne_zero).trans hsq, hn0⟩⟩
  · intro z hz
    obtain ⟨hzp, _, hsq⟩ := (hS z).mp hz
    exact (hzp.pow_dvd_iff_le_factorization hn0).mp hsq
  · have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
    have hself := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self hn0
    rw [← Finset.mul_prod_erase _ _ h2] at hprod hself
    have ha' : 1 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
    have hx2 : (2 : ℕ) ≤ 2 ^ n.factorization 2 := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha'
    have hpos : ∀ p ∈ n.primeFactors.erase 2, (0 : ℚ) < (p : ℚ) ^ n.factorization p := by
      intro p hp
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos
      positivity
    have hBpos : (0 : ℚ) < ∏ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p :=
      Finset.prod_pos hpos
    have hq : ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) =
        (∏ p ∈ n.primeFactors.erase 2, (1 + (p : ℚ) ^ n.factorization p)) /
          ∏ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have := (hpos p hp).ne'
      field_simp <;> ring
    have hbal : (1 + (2 : ℚ) ^ n.factorization 2) *
        (∏ p ∈ n.primeFactors.erase 2, (1 + (p : ℚ) ^ n.factorization p)) =
        2 * (2 : ℚ) ^ n.factorization 2 *
          ∏ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p := by
      have h := congrArg (fun m : ℕ => (m : ℚ)) hprod
      have h' := congrArg (fun m : ℕ => (m : ℚ)) hself
      simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
        Nat.cast_ofNat] at h h'
      rw [h, ← h']
      ring
    have hx : (2 : ℚ) ≤ (2 : ℚ) ^ n.factorization 2 := by exact_mod_cast hx2
    rw [hq]
    generalize (∏ p ∈ n.primeFactors.erase 2, (1 + (p : ℚ) ^ n.factorization p)) = A at hbal ⊢
    generalize (∏ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p) = B at hbal hBpos ⊢
    generalize (2 : ℚ) ^ n.factorization 2 = x at hbal hx ⊢
    have h1x : (0 : ℚ) < 1 + x := by linarith
    constructor
    · rw [le_div_iff₀ hBpos]
      nlinarith [mul_pos hBpos h1x, h1x, hBpos, hx, hbal]
    · rw [div_lt_iff₀ hBpos]
      nlinarith [mul_pos hBpos h1x, h1x, hBpos, hx, hbal]
