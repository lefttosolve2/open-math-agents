import OMAStatements.S_oeis_a007223
import Mathlib

/-!
# Proof of OEIS A007223

We prove R. J. Mathar's conjecture for OEIS A007223: for every `n ≥ 1`,
`a007223 n = catalanConj n`, where
`a007223 n = (∑ k ∈ (Nat.gcd (n + 2) n).divisors, φ(k) * C(2n / k, (n + 2) / k)) / n`
and `catalanConj n` is the `x^n` coefficient of `(A(x)^2 + A(x^2)) / 2` with
`A(x) = ∑_{k ≥ 1} C_k x^k`.

The proof proceeds in three elementary steps:
1. By Segner's recurrence (`catalan_succ`), removing the `k = 0` and `k = n` terms gives
   `∑ k ∈ Finset.Icc 1 (n - 1), C_k * C_{n - k} = C_{n + 1} - 2 * C_n`.
2. Expressing Catalan numbers via central binomial coefficients and comparing factorials gives
   `(C_{n + 1} - 2 * C_n) / 2 = C(2n, n + 2) / n` for all `n ≥ 1`, and
   `C(2m, m + 1) / (2m) = C_m / 2` for all `m ≥ 1`.
3. Since `gcd(n + 2, n) = gcd(2, n)` is `1` for odd `n` and `2` for even `n = 2m`,
   evaluating the divisor sum directly matches `catalanConj n` in both parities.
-/

namespace OMA.A007223Proof

open OMA.S_oeis_a007223
open scoped BigOperators

private lemma succ_mul_catalan (n : ℕ) : (n + 1) * catalan n = Nat.choose (2 * n) n := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
  exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)

private lemma sum_catalan_Icc_nat (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 (n - 1), catalan k * catalan (n - k)) + 2 * catalan n =
      catalan (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [catalan_succ (m + 1)]
  rw [Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (m + 1 - i))]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero, catalan_zero, one_mul, mul_one]
  have hbij :
      ∑ k ∈ Finset.Icc 1 m, catalan k * catalan (m + 1 - k) =
        ∑ i ∈ Finset.range m, catalan (i + 1) * catalan (m + 1 - (i + 1)) := by
    symm
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      rfl
  simp only [Nat.add_sub_cancel]
  rw [hbij]
  ring

private lemma sum_catalan_Icc (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (catalan k : ℚ) * (catalan (n - k) : ℚ) =
      (catalan (n + 1) : ℚ) - 2 * (catalan n : ℚ) := by
  have h :
      ((∑ k ∈ Finset.Icc 1 (n - 1), catalan k * catalan (n - k) : ℕ) : ℚ) +
          2 * (catalan n : ℚ) =
        (catalan (n + 1) : ℚ) := by
    exact_mod_cast sum_catalan_Icc_nat n hn
  push_cast at h
  linarith

private lemma catalan_diff_div_two (n : ℕ) (hn : 1 ≤ n) :
    ((catalan (n + 1) : ℚ) - 2 * (catalan n : ℚ)) / 2 =
      (Nat.choose (2 * n) (n + 2) : ℚ) / (n : ℚ) := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · norm_num [catalan_one, catalan_succ]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hc1 : ((m + 3 : ℕ) : ℚ) * (catalan (m + 2) : ℚ) =
        (Nat.choose (2 * (m + 2)) (m + 2) : ℚ) := by
      exact_mod_cast succ_mul_catalan (m + 2)
    have hc2 : ((m + 4 : ℕ) : ℚ) * (catalan (m + 3) : ℚ) =
        (Nat.choose (2 * (m + 3)) (m + 3) : ℚ) := by
      exact_mod_cast succ_mul_catalan (m + 3)
    have hf1 :
        (Nat.choose (2 * (m + 2)) (m + 2) : ℚ) *
            ((m + 2).factorial : ℚ) * ((m + 2).factorial : ℚ) =
          ((2 * (m + 2)).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m + 2 ≤ 2 * (m + 2) by omega)
      have hsub : 2 * (m + 2) - (m + 2) = m + 2 := by omega
      rw [hsub] at h
      exact_mod_cast h
    have hf2 :
        (Nat.choose (2 * (m + 3)) (m + 3) : ℚ) *
            ((m + 3).factorial : ℚ) * ((m + 3).factorial : ℚ) =
          ((2 * (m + 3)).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m + 3 ≤ 2 * (m + 3) by omega)
      have hsub : 2 * (m + 3) - (m + 3) = m + 3 := by omega
      rw [hsub] at h
      exact_mod_cast h
    have hf3 :
        (Nat.choose (2 * (m + 2)) (m + 4) : ℚ) *
            ((m + 4).factorial : ℚ) * (m.factorial : ℚ) =
          ((2 * (m + 2)).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m + 4 ≤ 2 * (m + 2) by omega)
      have hsub : 2 * (m + 2) - (m + 4) = m := by omega
      rw [hsub] at h
      exact_mod_cast h
    have hfac_m1 : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_m2 : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_m3 : ((m + 3).factorial : ℚ) = ((m : ℚ) + 3) * ((m + 2).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_m4 : ((m + 4).factorial : ℚ) = ((m : ℚ) + 4) * ((m + 3).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_2m :
        ((2 * (m + 3)).factorial : ℚ) =
          (2 * (m : ℚ) + 6) * (2 * (m : ℚ) + 5) * ((2 * (m + 2)).factorial : ℚ) := by
      have h1 : 2 * (m + 3) = (2 * (m + 2) + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hpos_m : (m.factorial : ℚ) ≠ 0 := by positivity
    have hpos_m1 : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
    have hpos_m2 : ((m + 2).factorial : ℚ) ≠ 0 := by positivity
    have hpos_m3 : ((m + 3).factorial : ℚ) ≠ 0 := by positivity
    have hpos_m4 : ((m + 4).factorial : ℚ) ≠ 0 := by positivity
    have hch1 :
        (Nat.choose (2 * (m + 2)) (m + 2) : ℚ) =
          ((2 * (m + 2)).factorial : ℚ) / (((m + 2).factorial : ℚ) * ((m + 2).factorial : ℚ)) := by
      field_simp; linarith
    have hch2 :
        (Nat.choose (2 * (m + 3)) (m + 3) : ℚ) =
          ((2 * (m + 3)).factorial : ℚ) / (((m + 3).factorial : ℚ) * ((m + 3).factorial : ℚ)) := by
      field_simp; linarith
    have hch3 :
        (Nat.choose (2 * (m + 2)) (m + 4) : ℚ) =
          ((2 * (m + 2)).factorial : ℚ) / (((m + 4).factorial : ℚ) * (m.factorial : ℚ)) := by
      field_simp; linarith
    have hcat1 :
        (catalan (m + 2) : ℚ) =
          (Nat.choose (2 * (m + 2)) (m + 2) : ℚ) / ((m : ℚ) + 3) := by
      push_cast at hc1
      have hne : ((m : ℚ) + 3) ≠ 0 := by positivity
      field_simp; linarith
    have hcat2 :
        (catalan (m + 3) : ℚ) =
          (Nat.choose (2 * (m + 3)) (m + 3) : ℚ) / ((m : ℚ) + 4) := by
      push_cast at hc2
      have hne : ((m : ℚ) + 4) ≠ 0 := by positivity
      field_simp; linarith
    rw [show m + 2 + 1 = m + 3 by omega, show m + 2 + 2 = m + 4 by omega]
    rw [hcat1, hcat2, hch1, hch2, hch3, hfac_2m, hfac_m4, hfac_m3, hfac_m2, hfac_m1]
    push_cast
    have hne1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hne2 : ((m : ℚ) + 2) ≠ 0 := by positivity
    have hne3 : ((m : ℚ) + 3) ≠ 0 := by positivity
    have hne4 : ((m : ℚ) + 4) ≠ 0 := by positivity
    field_simp
    ring

private lemma choose_two_mul_succ_div (m : ℕ) (hm : 1 ≤ m) :
    (Nat.choose (2 * m) (m + 1) : ℚ) / (2 * (m : ℚ)) = (catalan m : ℚ) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hc : ((k + 2 : ℕ) : ℚ) * (catalan (k + 1) : ℚ) =
      (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) := by
    exact_mod_cast succ_mul_catalan (k + 1)
  have hf1 :
      (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) *
          ((k + 1).factorial : ℚ) * ((k + 1).factorial : ℚ) =
        ((2 * (k + 1)).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
    have hsub : 2 * (k + 1) - (k + 1) = k + 1 := by omega
    rw [hsub] at h
    exact_mod_cast h
  have hf2 :
      (Nat.choose (2 * (k + 1)) (k + 2) : ℚ) *
          ((k + 2).factorial : ℚ) * (k.factorial : ℚ) =
        ((2 * (k + 1)).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k + 2 ≤ 2 * (k + 1) by omega)
    have hsub : 2 * (k + 1) - (k + 2) = k := by omega
    rw [hsub] at h
    exact_mod_cast h
  have hfac_k1 : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac_k2 : ((k + 2).factorial : ℚ) = ((k : ℚ) + 2) * ((k + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpos_k : (k.factorial : ℚ) ≠ 0 := by positivity
  have hpos_k1 : ((k + 1).factorial : ℚ) ≠ 0 := by positivity
  have hpos_k2 : ((k + 2).factorial : ℚ) ≠ 0 := by positivity
  have hch1 :
      (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) =
        ((2 * (k + 1)).factorial : ℚ) / (((k + 1).factorial : ℚ) * ((k + 1).factorial : ℚ)) := by
    field_simp; linarith
  have hch2 :
      (Nat.choose (2 * (k + 1)) (k + 2) : ℚ) =
        ((2 * (k + 1)).factorial : ℚ) / (((k + 2).factorial : ℚ) * (k.factorial : ℚ)) := by
    field_simp; linarith
  have hcat :
      (catalan (k + 1) : ℚ) =
        (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) / ((k : ℚ) + 2) := by
    push_cast at hc
    have hne : ((k : ℚ) + 2) ≠ 0 := by positivity
    field_simp; linarith
  rw [show k + 1 + 1 = k + 2 by omega]
  rw [hcat, hch1, hch2, hfac_k2, hfac_k1]
  push_cast
  have hne1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hne2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  field_simp

private lemma gcd_add_two_self (n : ℕ) :
    Nat.gcd (n + 2) n = if 2 ∣ n then 2 else 1 := by
  have hgcd : Nat.gcd (n + 2) n = Nat.gcd 2 n := by
    rw [Nat.gcd_comm, add_comm, Nat.gcd_add_self_right, Nat.gcd_comm]
  rw [hgcd]
  by_cases h : 2 ∣ n
  · rw [if_pos h]
    exact Nat.gcd_eq_left h
  · rw [if_neg h]
    have hdvd : Nat.gcd 2 n ∣ 2 := Nat.gcd_dvd_left 2 n
    have hle : Nat.gcd 2 n ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hpos : 0 < Nat.gcd 2 n := Nat.gcd_pos_of_pos_left n (by omega)
    have hne2 : Nat.gcd 2 n ≠ 2 := by
      intro heq
      exact h (heq ▸ Nat.gcd_dvd_right 2 n)
    omega

theorem main_proof : ∀ n : ℕ, 1 ≤ n → a007223 n = catalanConj n := by
  intro n hn
  unfold a007223 catalanConj
  rw [sum_catalan_Icc n hn, gcd_add_two_self n]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2, if_pos h2]
    obtain ⟨m, rfl⟩ := h2
    have hm : 1 ≤ m := by omega
    have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hdiv2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [Nat.totient_one, Nat.totient_two, Nat.cast_one, one_mul, Nat.div_one]
    have h1 : 2 * (2 * m) / 2 = 2 * m := by omega
    have h2' : (2 * m + 2) / 2 = m + 1 := by omega
    have h3 : 2 * m / 2 = m := by omega
    rw [h1, h2', h3, add_div, ← catalan_diff_div_two (2 * m) hn]
    have hterm := choose_two_mul_succ_div m hm
    push_cast at hterm ⊢
    linarith
  · rw [if_neg h2, if_neg h2]
    have hdiv1 : (1 : ℕ).divisors = {1} := by decide
    rw [hdiv1, Finset.sum_singleton]
    simp only [Nat.totient_one, Nat.cast_one, one_mul, Nat.div_one, add_zero]
    exact (catalan_diff_div_two n hn).symm

end OMA.A007223Proof

open OMA.A007223Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a007223.main :=
  main_proof
