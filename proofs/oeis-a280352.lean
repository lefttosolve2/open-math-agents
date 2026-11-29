import OMAStatements.S_oeis_a280352
import Mathlib

/-!
# Proof of the consecutive-term ratio conjecture for OEIS A280352

We prove that for `a n = ∑ k ∈ range (n + 1), n.choose ((k + 1) * (k + 2) / 2 - 1)`,
the consecutive-term ratio `(a (n + 1) : ℝ) / a n` converges to `2` as `n → ∞`.

By Pascal's identity, `a (n + 1) = a n + b n`, where `b n` replaces each positive
triangular index `T k` by `T k - 1`. Near the central region `|T k - n / 2| ≤ δ * n`,
the ratio `n.choose (T k - 1) / n.choose (T k)` is within `6 * δ` of `1`. Outside this
region, unimodality and the geometric decay ratio `(1 - δ) / (1 + δ)` show that each
tail term is exponentially smaller than the central anchor term `n.choose (T (Nat.sqrt n)) ≤ a n`.
Hence `b n / a n → 1` and `a (n + 1) / a n = 1 + b n / a n → 2`.
-/

namespace OMA.S_oeis_a280352_proof

open Finset Filter
open scoped Topology

private def T (k : ℕ) : ℕ := (k + 1) * (k + 2) / 2 - 1

private def aSeq (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), n.choose (T k)

private def bSeq (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), if T k = 0 then 0 else n.choose (T k - 1)

private lemma two_mul_T (k : ℕ) : 2 * T k = k * k + 3 * k := by
  unfold T
  have h2 : 2 ∣ (k + 1) * (k + 2) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + m + 1) * (m + 1), by ring⟩
    · exact ⟨(m + 1) * (2 * m + 3), by ring⟩
  rcases h2 with ⟨q, hq⟩
  have hdiv : (k + 1) * (k + 2) / 2 = q := by
    rw [hq, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hdiv]
  have hq1 : 1 ≤ q := by nlinarith
  have hsub : 2 * (q - 1) + 2 = 2 * q := by omega
  nlinarith

private lemma aSeq_succ (n : ℕ) : aSeq (n + 1) = aSeq n + bSeq n := by
  unfold aSeq bSeq
  rw [sum_range_succ, ← sum_add_distrib]
  have hlast : (n + 1).choose (T (n + 1)) = 0 := by
    apply Nat.choose_eq_zero_of_lt
    have h := two_mul_T (n + 1)
    nlinarith
  rw [hlast, add_zero]
  apply sum_congr rfl
  intro k _
  by_cases h0 : T k = 0
  · simp [h0]
  · rw [if_neg h0]
    have h1 : T k = (T k - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm
    conv_lhs => rw [h1]
    rw [Nat.choose_succ_succ, add_comm]
    simp [Nat.succ_eq_add_one, ← h1]

private lemma aSeq_pos (n : ℕ) : 0 < aSeq n := by
  have h0 : 0 ∈ range (n + 1) := mem_range.mpr (Nat.succ_pos n)
  have hle : n.choose (T 0) ≤ aSeq n :=
    single_le_sum (f := fun k => n.choose (T k)) (fun _ _ => Nat.zero_le _) h0
  have hT0 : T 0 = 0 := by decide
  rw [hT0, Nat.choose_zero_right] at hle
  omega

private lemma choose_mul_eq (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (n.choose (m - 1) : ℝ) * ((n : ℝ) - (m : ℝ) + 1) = (n.choose m : ℝ) * (m : ℝ) := by
  have hnat : n.choose m * m = n.choose (m - 1) * (n - (m - 1)) := by
    have h := Nat.choose_succ_right_eq n (m - 1)
    rwa [Nat.sub_add_cancel hm1] at h
  have hcast : ((n.choose m * m : ℕ) : ℝ) = ((n.choose (m - 1) * (n - (m - 1)) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast [Nat.cast_sub hm1, Nat.cast_sub (by omega : m - 1 ≤ n)] at hcast
  linarith

private lemma choose_mono_half {n : ℕ} :
    ∀ {i j : ℕ}, i ≤ j → 2 * j ≤ n → n.choose i ≤ n.choose j := by
  intro i j hij hj
  induction j with
  | zero =>
    have hi : i = 0 := Nat.le_zero.mp hij
    rw [hi]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
      have h1 : n.choose i ≤ n.choose j := ih hij' (by omega)
      have h2 : n.choose j ≤ n.choose (j + 1) := by
        have hmul := Nat.choose_succ_right_eq n j
        have hle : n.choose j * (j + 1) ≤ n.choose (j + 1) * (j + 1) := by
          rw [hmul]
          exact Nat.mul_le_mul_left _ (by omega)
        exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos j)
      exact h1.trans h2

private lemma choose_le_of_le_of_add_le {n j r : ℕ} (hjr : j ≤ r) (hadd : j + r ≤ n) :
    n.choose j ≤ n.choose r := by
  by_cases hr : 2 * r ≤ n
  · exact choose_mono_half hjr hr
  · have hrn : r ≤ n := by omega
    rw [← Nat.choose_symm hrn]
    exact choose_mono_half (by omega) (by omega)

private lemma lower_tail_step {n j : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hj1 : 1 ≤ j) (hj : (j : ℝ) ≤ (1 / 2 - δ / 2) * n) :
    (n.choose (j - 1) : ℝ) ≤ ((1 - δ) / (1 + δ)) * (n.choose j : ℝ) := by
  have hjn : j ≤ n := by
    have : (j : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have heq := choose_mul_eq n j hj1 hjn
  have hden : (0 : ℝ) < (n : ℝ) - (j : ℝ) + 1 := by
    have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
    linarith
  have h1d : (0 : ℝ) < 1 + δ := by linarith
  have hkey : (j : ℝ) * (1 + δ) ≤ ((n : ℝ) - (j : ℝ) + 1) * (1 - δ) := by nlinarith
  have hc0 : (0 : ℝ) ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
  have hmul : (n.choose (j - 1) : ℝ) * ((n : ℝ) - (j : ℝ) + 1) * (1 + δ) ≤
      (n.choose j : ℝ) * (1 - δ) * ((n : ℝ) - (j : ℝ) + 1) := by
    nlinarith
  have hmul2 : (n.choose (j - 1) : ℝ) * (1 + δ) ≤ (n.choose j : ℝ) * (1 - δ) := by
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1d]
  linarith

private lemma lower_tail_pow {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    ∀ (d m : ℕ), ((m + d : ℕ) : ℝ) ≤ (1 / 2 - δ / 2) * n →
      (n.choose m : ℝ) ≤ ((1 - δ) / (1 + δ)) ^ d * (n.choose (m + d) : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro m _
    simp
  | succ d ih =>
    intro m hmd
    have hstep : (n.choose m : ℝ) ≤ ((1 - δ) / (1 + δ)) * (n.choose (m + 1) : ℝ) := by
      have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (1 / 2 - δ / 2) * n := by
        have : (m + 1 : ℕ) ≤ m + (d + 1) := by omega
        have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((m + (d + 1) : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      simpa using lower_tail_step hδ0 hδ1 (Nat.succ_pos m) hm1
    have hih : (n.choose (m + 1) : ℝ) ≤
        ((1 - δ) / (1 + δ)) ^ d * (n.choose (m + 1 + d) : ℝ) := by
      apply ih (m + 1)
      have heq : m + 1 + d = m + (d + 1) := by omega
      rwa [heq]
    have hq0 : (0 : ℝ) ≤ (1 - δ) / (1 + δ) := div_nonneg (by linarith) (by linarith)
    have hcomb : (n.choose m : ℝ) ≤
        ((1 - δ) / (1 + δ)) * (((1 - δ) / (1 + δ)) ^ d * (n.choose (m + 1 + d) : ℝ)) :=
      hstep.trans (mul_le_mul_of_nonneg_left hih hq0)
    have heq : m + 1 + d = m + (d + 1) := by omega
    rw [heq] at hcomb
    rw [pow_succ', mul_assoc]
    exact hcomb

private lemma upper_tail_pow {n m d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hmn : m ≤ n) (hdm : d ≤ m) (hmd : (1 / 2 + δ / 2) * n ≤ ((m - d : ℕ) : ℝ)) :
    (n.choose m : ℝ) ≤ ((1 - δ) / (1 + δ)) ^ d * (n.choose (m - d) : ℝ) := by
  have h1 : n.choose m = n.choose (n - m) := (Nat.choose_symm hmn).symm
  have h2 : n.choose (m - d) = n.choose (n - m + d) := by
    have hsub : n - (m - d) = n - m + d := by omega
    rw [← hsub, Nat.choose_symm (by omega)]
  rw [h1, h2]
  apply lower_tail_pow hδ0 hδ1 d (n - m)
  have hcast1 : ((n - m + d : ℕ) : ℝ) = (n : ℝ) - ((m - d : ℕ) : ℝ) := by
    have : n - m + d + (m - d) = n := by omega
    have h := congrArg (Nat.cast (R := ℝ)) this
    push_cast at h ⊢
    linarith
  linarith

private lemma middle_bounds {n m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hn : 1 ≤ δ * n) (hlo : (1 / 2 - δ) * n ≤ m) (hhi : (m : ℝ) ≤ (1 / 2 + δ) * n) :
    (1 - 6 * δ) * (n.choose m : ℝ) ≤ (n.choose (m - 1) : ℝ) ∧
    (n.choose (m - 1) : ℝ) ≤ (1 + 6 * δ) * (n.choose m : ℝ) := by
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast this
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have heq := choose_mul_eq n m hm1 hmn
  have hc0 : (0 : ℝ) ≤ (n.choose m : ℝ) := Nat.cast_nonneg _
  have hc1 : (0 : ℝ) ≤ (n.choose (m - 1) : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by nlinarith
  constructor
  · have h1 : (n.choose (m - 1) : ℝ) * ((1 / 2 + 2 * δ) * n) ≥ (n.choose m : ℝ) * ((1 / 2 - δ) * n) := by
      nlinarith
    have h2 : (1 - 6 * δ) * ((1 / 2 + 2 * δ) * n) ≤ (1 / 2 - δ) * n := by nlinarith
    have hpos : (0 : ℝ) < (1 / 2 + 2 * δ) * n := by nlinarith
    nlinarith
  · have h1 : (n.choose (m - 1) : ℝ) * ((1 / 2 - δ) * n) ≤ (n.choose m : ℝ) * ((1 / 2 + δ) * n) := by
      nlinarith
    have h2 : (1 / 2 + δ) * n ≤ (1 + 6 * δ) * ((1 / 2 - δ) * n) := by nlinarith
    have hpos : (0 : ℝ) < (1 / 2 - δ) * n := by nlinarith
    nlinarith

private lemma one_add_pow_ge_quad {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    1 + (m : ℝ) * c + ((m : ℝ) * ((m : ℝ) - 1) / 2) * c ^ 2 ≤ (1 + c) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hm : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      cases m with
      | zero => norm_num
      | succ k =>
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast
        nlinarith
    have h1c : (0 : ℝ) ≤ 1 + c := by linarith
    have hmul : (1 + c) * (1 + (m : ℝ) * c + ((m : ℝ) * ((m : ℝ) - 1) / 2) * c ^ 2) ≤
        (1 + c) ^ (m + 1) := by
      rw [pow_succ' (1 + c) m]
      exact mul_le_mul_of_nonneg_left ih h1c
    have hexp : (1 + c) * (1 + (m : ℝ) * c + ((m : ℝ) * ((m : ℝ) - 1) / 2) * c ^ 2) =
        1 + ((m : ℝ) + 1) * c + (((m : ℝ) + 1) * (((m : ℝ) + 1) - 1) / 2) * c ^ 2 +
        ((m : ℝ) * ((m : ℝ) - 1) / 2) * c ^ 3 := by
      ring
    have hc3 : (0 : ℝ) ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * c ^ 3 := by positivity
    push_cast
    linarith

private lemma outer_factor_small {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    ∃ N : ℕ, ∀ n ≥ N,
      ((n + 1 : ℕ) : ℝ) * ((1 - δ) / (1 + δ)) ^ (Nat.floor ((δ / 2) * n) - 1) ≤ δ := by
  set c : ℝ := 2 * δ / (1 - δ)
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  have h1c : 1 + c = ((1 - δ) / (1 + δ))⁻¹ := by
    have h1 : (1 - δ : ℝ) ≠ 0 := by linarith
    have h2 : (1 + δ : ℝ) ≠ 0 := by linarith
    simp only [c]
    field_simp
    ring
  obtain ⟨N1, hN1⟩ := exists_nat_gt (12 / δ)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (64 / (δ ^ 3 * c ^ 2))
  refine ⟨max (max N1 N2) 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  have hN1n : 12 / δ < (n : ℝ) :=
    lt_of_lt_of_le hN1 (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have hN2n : 64 / (δ ^ 3 * c ^ 2) < (n : ℝ) :=
    lt_of_lt_of_le hN2 (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hx6 : 6 ≤ (δ / 2) * (n : ℝ) := by
    have h12 : 12 < (n : ℝ) * δ := (div_lt_iff₀ hδ0).mp hN1n
    linarith
  set m : ℕ := Nat.floor ((δ / 2) * n) - 1
  have hfl : (δ / 2) * (n : ℝ) - 1 < (Nat.floor ((δ / 2) * n) : ℝ) :=
    Nat.sub_one_lt_floor ((δ / 2) * n)
  have hfl1 : 1 ≤ Nat.floor ((δ / 2) * n) := by
    have : (1 : ℝ) ≤ (Nat.floor ((δ / 2) * n) : ℝ) := by linarith
    exact_mod_cast this
  have hm_cast : (m : ℝ) = (Nat.floor ((δ / 2) * n) : ℝ) - 1 := by
    simp only [m]
    simpa using Nat.cast_sub hfl1
  have hm_ge : (δ / 4) * (n : ℝ) ≤ (m : ℝ) := by linarith
  have hm1_ge : (δ / 4) * (n : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hpow_ge : (δ ^ 2 * c ^ 2 / 32) * (n : ℝ) ^ 2 ≤ (1 + c) ^ m := by
    have hq := one_add_pow_ge_quad (le_of_lt hc0) m
    have hprod : ((δ / 4) * (n : ℝ)) * ((δ / 4) * (n : ℝ)) ≤ (m : ℝ) * ((m : ℝ) - 1) :=
      mul_le_mul hm_ge hm1_ge (by positivity) (by positivity)
    have hmc : 0 ≤ (m : ℝ) * c := by positivity
    nlinarith [sq_nonneg c]
  have hpow_pos : 0 < (1 + c) ^ m := by positivity
  have hqpow : ((1 - δ) / (1 + δ)) ^ m = ((1 + c) ^ m)⁻¹ := by
    rw [h1c, inv_pow, inv_inv]
  rw [hqpow, ← div_eq_mul_inv, div_le_iff₀ hpow_pos]
  have hstep1 : 64 < (n : ℝ) * (δ ^ 3 * c ^ 2) := (div_lt_iff₀ (by positivity)).mp hN2n
  have hstep2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
  have hstep3 : 2 * (n : ℝ) ≤ δ * ((δ ^ 2 * c ^ 2 / 32) * (n : ℝ) ^ 2) := by
    have : 64 * (n : ℝ) ≤ (n : ℝ) * (δ ^ 3 * c ^ 2) * (n : ℝ) := by nlinarith
    linarith
  push_cast
  nlinarith only [hstep2, hstep3, hpow_ge, hδ0]

private lemma anchor_bounds {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hn : 9 ≤ δ ^ 2 * n) :
    (1 / 2 - δ / 2) * n ≤ (T (Nat.sqrt n) : ℝ) ∧
    (T (Nat.sqrt n) : ℝ) ≤ (1 / 2 + δ / 2) * n := by
  set s := Nat.sqrt n
  have hs1 : s * s ≤ n := Nat.sqrt_le n
  have hs2 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have h2T : 2 * T s = s * s + 3 * s := two_mul_T s
  have h2T_r : 2 * (T s : ℝ) = (s : ℝ) * (s : ℝ) + 3 * (s : ℝ) := by exact_mod_cast h2T
  have hs1_r : (s : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs1
  have hs2_r : (n : ℝ) ≤ (s : ℝ) * (s : ℝ) + 2 * (s : ℝ) := by
    have : n ≤ s * s + 2 * s := by nlinarith
    exact_mod_cast this
  have h3s : 3 * (s : ℝ) ≤ δ * (n : ℝ) := by
    have hsq : (3 * (s : ℝ)) ^ 2 ≤ (δ * (n : ℝ)) ^ 2 := by nlinarith
    have hnn : 0 ≤ δ * (n : ℝ) := by positivity
    nlinarith
  constructor
  · nlinarith
  · nlinarith

private lemma outer_term_le {n m d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hanch : (1 / 2 - δ / 2) * n ≤ (T (Nat.sqrt n) : ℝ) ∧
             (T (Nat.sqrt n) : ℝ) ≤ (1 / 2 + δ / 2) * n)
    (hd : (d : ℝ) ≤ (δ / 2) * n)
    (hout : (m : ℝ) < (1 / 2 - δ) * n ∨ (1 / 2 + δ) * n < (m : ℝ)) :
    (n.choose m : ℝ) ≤ ((1 - δ) / (1 + δ)) ^ d * (aSeq n : ℝ) := by
  set s := Nat.sqrt n
  have hs_mem : s ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le (Nat.sqrt_le_self n))
  have hTs_le_a : (n.choose (T s) : ℝ) ≤ (aSeq n : ℝ) := by
    exact_mod_cast single_le_sum (f := fun k => n.choose (T k)) (fun _ _ => Nat.zero_le _) hs_mem
  have hq0 : (0 : ℝ) ≤ ((1 - δ) / (1 + δ)) ^ d := by
    apply pow_nonneg
    exact div_nonneg (by linarith) (by linarith)
  rcases hout with hlo | hhi
  · have hmd : ((m + d : ℕ) : ℝ) ≤ (1 / 2 - δ / 2) * n := by
      push_cast
      linarith
    have h1 := lower_tail_pow hδ0 hδ1 d m hmd
    have h2 : n.choose (m + d) ≤ n.choose (T s) := by
      apply choose_le_of_le_of_add_le
      · have : ((m + d : ℕ) : ℝ) ≤ (T s : ℝ) := by linarith
        exact_mod_cast this
      · have : ((m + d + T s : ℕ) : ℝ) ≤ (n : ℝ) := by
          push_cast
          linarith
        exact_mod_cast this
    have h2r : (n.choose (m + d) : ℝ) ≤ (aSeq n : ℝ) :=
      le_trans (by exact_mod_cast h2) hTs_le_a
    exact h1.trans (mul_le_mul_of_nonneg_left h2r hq0)
  · by_cases hmn : m ≤ n
    · have hdm : d ≤ m := by
        have : (d : ℝ) ≤ (m : ℝ) := by nlinarith
        exact_mod_cast this
      have hmd : (1 / 2 + δ / 2) * n ≤ ((m - d : ℕ) : ℝ) := by
        rw [Nat.cast_sub hdm]
        linarith
      have h1 := upper_tail_pow hδ0 hδ1 hmn hdm hmd
      have h2 : n.choose (m - d) ≤ n.choose (T s) := by
        rw [← Nat.choose_symm (by omega : m - d ≤ n)]
        apply choose_le_of_le_of_add_le
        · have : ((n - (m - d) : ℕ) : ℝ) ≤ (T s : ℝ) := by
            rw [Nat.cast_sub (by omega : m - d ≤ n)]
            linarith
          exact_mod_cast this
        · have : ((n - (m - d) + T s : ℕ) : ℝ) ≤ (n : ℝ) := by
            push_cast [Nat.cast_sub (by omega : m - d ≤ n)]
            linarith
          exact_mod_cast this
      have h2r : (n.choose (m - d) : ℝ) ≤ (aSeq n : ℝ) :=
        le_trans (by exact_mod_cast h2) hTs_le_a
      exact h1.trans (mul_le_mul_of_nonneg_left h2r hq0)
    · have hzero : n.choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero, Nat.cast_zero]
      exact mul_nonneg hq0 (Nat.cast_nonneg _)

private lemma tendsto_bSeq_div_aSeq :
    Tendsto (fun n : ℕ => (bSeq n : ℝ) / (aSeq n : ℝ)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 10) (1 / 10)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 10 := min_le_right _ _
  have hδε : 10 * δ ≤ ε := by
    have : δ ≤ ε / 10 := min_le_left _ _
    linarith
  obtain ⟨N0, hN0⟩ := outer_factor_small hδ0 hδ1
  obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / δ)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (9 / δ ^ 2)
  obtain ⟨N3, hN3⟩ := exists_nat_gt (4 / δ)
  refine ⟨max (max N0 N1) (max N2 N3), fun n hn => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ δ * (n : ℝ) := by
    have hlt : 1 / δ < (n : ℝ) :=
      lt_of_lt_of_le hN1 (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    linarith [(div_lt_iff₀ hδ0).mp hlt]
  have hn2 : 9 ≤ δ ^ 2 * (n : ℝ) := by
    have hlt : 9 / δ ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le hN2 (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    linarith [(div_lt_iff₀ (sq_pos_of_pos hδ0)).mp hlt]
  have hn3 : 2 ≤ (δ / 2) * (n : ℝ) := by
    have hlt : 4 / δ < (n : ℝ) :=
      lt_of_lt_of_le hN3 (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    linarith [(div_lt_iff₀ hδ0).mp hlt]
  have hanch := anchor_bounds hδ0 hn2
  set d : ℕ := Nat.floor ((δ / 2) * n)
  have hd_le : (d : ℝ) ≤ (δ / 2) * n := Nat.floor_le (by positivity)
  have hd_ge2 : 2 ≤ d := Nat.le_floor (by exact_mod_cast hn3)
  have hd1_le : ((d - 1 : ℕ) : ℝ) ≤ (δ / 2) * n := by
    have : (d - 1 : ℕ) ≤ d := Nat.sub_le d 1
    exact le_trans (by exact_mod_cast this) hd_le
  set q : ℝ := (1 - δ) / (1 + δ)
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hsmall : ((n + 1 : ℕ) : ℝ) * q ^ (d - 1) ≤ δ := hN0 n hn0
  set P : ℕ → Prop := fun k => (1 / 2 - δ) * n ≤ (T k : ℝ) ∧ (T k : ℝ) ≤ (1 / 2 + δ) * n
  classical
  set M := (range (n + 1)).filter P
  set O := (range (n + 1)).filter (fun k => ¬ P k)
  have ha_split : (aSeq n : ℝ) =
      (∑ k ∈ M, (n.choose (T k) : ℝ)) + (∑ k ∈ O, (n.choose (T k) : ℝ)) := by
    unfold aSeq
    push_cast
    exact (sum_filter_add_sum_filter_not (range (n + 1)) P _).symm
  have hb_split : (bSeq n : ℝ) =
      (∑ k ∈ M, (if T k = 0 then (0 : ℝ) else (n.choose (T k - 1) : ℝ))) +
      (∑ k ∈ O, (if T k = 0 then (0 : ℝ) else (n.choose (T k - 1) : ℝ))) := by
    have hcast : (bSeq n : ℝ) = ∑ k ∈ range (n + 1),
        (if T k = 0 then (0 : ℝ) else (n.choose (T k - 1) : ℝ)) := by
      unfold bSeq
      push_cast
      apply sum_congr rfl
      intro k _
      split_ifs <;> simp
    rw [hcast]
    exact (sum_filter_add_sum_filter_not (range (n + 1)) P _).symm
  have hO_card : (O.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    have hle : O.card ≤ (range (n + 1)).card := card_filter_le _ _
    rw [card_range] at hle
    exact_mod_cast hle
  have hOa : ∑ k ∈ O, (n.choose (T k) : ℝ) ≤ δ * (aSeq n : ℝ) := by
    have hterm : ∀ k ∈ O, (n.choose (T k) : ℝ) ≤ q ^ (d - 1) * (aSeq n : ℝ) := by
      intro k hk
      have hnotP : ¬ P k := (mem_filter.mp hk).2
      have hout : (T k : ℝ) < (1 / 2 - δ) * n ∨ (1 / 2 + δ) * n < (T k : ℝ) := by
        by_contra h
        push Not at h
        exact hnotP h
      exact outer_term_le hδ0 hδ1 hanch hd1_le hout
    calc ∑ k ∈ O, (n.choose (T k) : ℝ)
        ≤ ∑ _k ∈ O, (q ^ (d - 1) * (aSeq n : ℝ)) := sum_le_sum hterm
      _ = (O.card : ℝ) * (q ^ (d - 1) * (aSeq n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((n + 1 : ℕ) : ℝ) * (q ^ (d - 1) * (aSeq n : ℝ)) := by gcongr
      _ = (((n + 1 : ℕ) : ℝ) * q ^ (d - 1)) * (aSeq n : ℝ) := by ring
      _ ≤ δ * (aSeq n : ℝ) := by gcongr
  have hOb : ∑ k ∈ O, (if T k = 0 then (0 : ℝ) else (n.choose (T k - 1) : ℝ)) ≤
      δ * (aSeq n : ℝ) := by
    have hterm : ∀ k ∈ O,
        (if T k = 0 then (0 : ℝ) else (n.choose (T k - 1) : ℝ)) ≤ q ^ (d - 1) * (aSeq n : ℝ) := by
      intro k hk
      by_cases h0 : T k = 0
      · rw [if_pos h0]
        positivity
      · rw [if_neg h0]
        have hnotP : ¬ P k := (mem_filter.mp hk).2
        have hout : (T k : ℝ) < (1 / 2 - δ) * n ∨ (1 / 2 + δ) * n < (T k : ℝ) := by
          by_contra h
          push Not at h
          exact hnotP h
        rcases hout with hlo | hhi
        · have hlo' : ((T k - 1 : ℕ) : ℝ) < (1 / 2 - δ) * n := by
            have : (T k - 1 : ℕ) ≤ T k := Nat.sub_le _ 1
            have hcast : ((T k - 1 : ℕ) : ℝ) ≤ (T k : ℝ) := by exact_mod_cast this
            linarith
          exact outer_term_le hδ0 hδ1 hanch hd1_le (Or.inl hlo')
        · by_cases hmn : T k - 1 ≤ n
          · have hTk1 : 1 ≤ T k := Nat.pos_of_ne_zero h0
            have hdm : d - 1 ≤ T k - 1 := by
              have : ((d - 1 : ℕ) : ℝ) ≤ ((T k - 1 : ℕ) : ℝ) := by
                rw [Nat.cast_sub hTk1, Nat.cast_sub (by omega : 1 ≤ d)]
                nlinarith only [hd_le, hhi, hδ0, hδ1]
              exact_mod_cast this
            have hmd : (1 / 2 + δ / 2) * n ≤ (((T k - 1) - (d - 1) : ℕ) : ℝ) := by
              rw [Nat.cast_sub hdm, Nat.cast_sub hTk1, Nat.cast_sub (by omega : 1 ≤ d)]
              linarith only [hd_le, hhi]
            have h1 := upper_tail_pow hδ0 hδ1 hmn hdm hmd
            set s := Nat.sqrt n
            have hs_mem : s ∈ range (n + 1) :=
              mem_range.mpr (Nat.lt_succ_of_le (Nat.sqrt_le_self n))
            have hTs_le_a : (n.choose (T s) : ℝ) ≤ (aSeq n : ℝ) := by
              exact_mod_cast single_le_sum (f := fun k => n.choose (T k))
                (fun _ _ => Nat.zero_le _) hs_mem
            have h2 : n.choose ((T k - 1) - (d - 1)) ≤ n.choose (T s) := by
              rw [← Nat.choose_symm (by omega : (T k - 1) - (d - 1) ≤ n)]
              apply choose_le_of_le_of_add_le
              · have : ((n - ((T k - 1) - (d - 1)) : ℕ) : ℝ) ≤ (T s : ℝ) := by
                  rw [Nat.cast_sub (by omega : (T k - 1) - (d - 1) ≤ n)]
                  linarith only [hmd, hanch.1]
                exact_mod_cast this
              · have : ((n - ((T k - 1) - (d - 1)) + T s : ℕ) : ℝ) ≤ (n : ℝ) := by
                  push_cast [Nat.cast_sub (by omega : (T k - 1) - (d - 1) ≤ n)]
                  linarith only [hmd, hanch.2]
                exact_mod_cast this
            have h2r : (n.choose ((T k - 1) - (d - 1)) : ℝ) ≤ (aSeq n : ℝ) :=
              le_trans (by exact_mod_cast h2) hTs_le_a
            exact h1.trans (mul_le_mul_of_nonneg_left h2r (pow_nonneg (le_of_lt hq0) _))
          · have hzero : n.choose (T k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            rw [hzero, Nat.cast_zero]
            positivity
    calc ∑ k ∈ O, (if T k = 0 then (0 : ℝ) else (n.choose (T k - 1) : ℝ))
        ≤ ∑ _k ∈ O, (q ^ (d - 1) * (aSeq n : ℝ)) := sum_le_sum hterm
      _ = (O.card : ℝ) * (q ^ (d - 1) * (aSeq n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((n + 1 : ℕ) : ℝ) * (q ^ (d - 1) * (aSeq n : ℝ)) := by gcongr
      _ = (((n + 1 : ℕ) : ℝ) * q ^ (d - 1)) * (aSeq n : ℝ) := by ring
      _ ≤ δ * (aSeq n : ℝ) := by gcongr
  have hM_lo : (1 - 6 * δ) * (∑ k ∈ M, (n.choose (T k) : ℝ)) ≤
      ∑ k ∈ M, (if T k = 0 then (0 : ℝ) else (n.choose (T k - 1) : ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hP : P k := (mem_filter.mp hk).2
    have hTk0 : T k ≠ 0 := by
      intro h0
      have : (1 / 2 - δ) * n ≤ (0 : ℝ) := by simpa [h0] using hP.1
      nlinarith only [this, hn1, hδ0, hδ1]
    rw [if_neg hTk0]
    exact (middle_bounds hδ0 hδ1 hn1 hP.1 hP.2).1
  have hM_hi : ∑ k ∈ M, (if T k = 0 then (0 : ℝ) else (n.choose (T k - 1) : ℝ)) ≤
      (1 + 6 * δ) * (∑ k ∈ M, (n.choose (T k) : ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hP : P k := (mem_filter.mp hk).2
    have hTk0 : T k ≠ 0 := by
      intro h0
      have : (1 / 2 - δ) * n ≤ (0 : ℝ) := by simpa [h0] using hP.1
      nlinarith only [this, hn1, hδ0, hδ1]
    rw [if_neg hTk0]
    exact (middle_bounds hδ0 hδ1 hn1 hP.1 hP.2).2
  have hOa_nn : (0 : ℝ) ≤ ∑ k ∈ O, (n.choose (T k) : ℝ) :=
    sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hOb_nn : (0 : ℝ) ≤ ∑ k ∈ O, (if T k = 0 then (0 : ℝ) else (n.choose (T k - 1) : ℝ)) :=
    sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  have ha_pos : (0 : ℝ) < (aSeq n : ℝ) := by exact_mod_cast aSeq_pos n
  have hb_lo : (1 - 7 * δ) * (aSeq n : ℝ) ≤ (bSeq n : ℝ) := by
    have hMa : (1 - δ) * (aSeq n : ℝ) ≤ ∑ k ∈ M, (n.choose (T k) : ℝ) := by
      linarith only [ha_split, hOa]
    have h16 : (0 : ℝ) ≤ 1 - 6 * δ := by linarith only [hδ1]
    have h1 : (1 - 6 * δ) * ((1 - δ) * (aSeq n : ℝ)) ≤ (bSeq n : ℝ) := by
      nlinarith only [hMa, hM_lo, hb_split, hOb_nn, h16]
    have h2 : (1 - 7 * δ) * (aSeq n : ℝ) ≤ (1 - 6 * δ) * ((1 - δ) * (aSeq n : ℝ)) := by
      have : 0 ≤ 6 * δ ^ 2 * (aSeq n : ℝ) := by positivity
      linarith only [this]
    linarith only [h1, h2]
  have hb_hi : (bSeq n : ℝ) ≤ (1 + 7 * δ) * (aSeq n : ℝ) := by
    have hMa : ∑ k ∈ M, (n.choose (T k) : ℝ) ≤ (aSeq n : ℝ) := by
      linarith only [ha_split, hOa_nn]
    have h16 : (0 : ℝ) ≤ 1 + 6 * δ := by linarith only [hδ0]
    nlinarith only [hMa, hM_hi, hb_split, hOb, h16]
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hdiv : 1 - 7 * δ ≤ (bSeq n : ℝ) / (aSeq n : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      exact hb_lo
    linarith only [hdiv, hδ0, hδε]
  · have hdiv : (bSeq n : ℝ) / (aSeq n : ℝ) ≤ 1 + 7 * δ := by
      rw [div_le_iff₀ ha_pos]
      exact hb_hi
    linarith only [hdiv, hδ0, hδε]

lemma main_proof : type_of% @OMA.S_oeis_a280352.main := by
  have heq : (fun n : ℕ =>
      ((∑ k ∈ range (n + 1 + 1), (n + 1).choose (((k + 1) * (k + 2)) / 2 - 1) : ℕ) : ℝ) /
      ((∑ k ∈ range (n + 1), n.choose (((k + 1) * (k + 2)) / 2 - 1) : ℕ) : ℝ)) =
      (fun n : ℕ => 1 + (bSeq n : ℝ) / (aSeq n : ℝ)) := by
    funext n
    change (aSeq (n + 1) : ℝ) / (aSeq n : ℝ) = 1 + (bSeq n : ℝ) / (aSeq n : ℝ)
    rw [aSeq_succ, Nat.cast_add, add_div, div_self (ne_of_gt (by exact_mod_cast aSeq_pos n))]
  change Tendsto _ atTop (𝓝 2)
  rw [heq]
  have h := tendsto_const_nhds (x := (1 : ℝ)).add tendsto_bSeq_div_aSeq
  norm_num at h
  exact h

end OMA.S_oeis_a280352_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a280352.main :=
  OMA.S_oeis_a280352_proof.main_proof
