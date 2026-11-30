import OMAStatements.S_mo_159719
import Mathlib

namespace OMA.S_mo_159719

open Filter MeasureTheory Topology

private lemma exp_I_mul_re (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma exp_I_mul_im (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma pochhammerC_eq_Gamma_div {a : ℂ} (ha : ∀ j : ℕ, a + (j : ℂ) ≠ 0) (k : ℕ) :
    pochhammerC a k = Complex.Gamma (a + (k : ℂ)) / Complex.Gamma a := by
  induction k with
  | zero =>
    have hg : Complex.Gamma a ≠ 0 := by
      intro h
      rw [Complex.Gamma_eq_zero_iff] at h
      rcases h with ⟨m, hm⟩
      exact ha m (by rw [hm]; ring)
    simp [pochhammerC, hg]
  | succ k ih =>
    rw [pochhammerC, Finset.prod_range_succ, ← pochhammerC, ih]
    have hadd : a + ((k + 1 : ℕ) : ℂ) = (a + (k : ℂ)) + 1 := by push_cast; ring
    rw [hadd, Complex.Gamma_add_one _ (ha k)]
    ring

private lemma pochhammerC_neg_nat (n k : ℕ) (hk : k ≤ n) :
    pochhammerC (-(n : ℂ)) k =
      (-1 : ℂ) ^ k * ((Nat.factorial n : ℂ) / (Nat.factorial (n - k) : ℂ)) := by
  induction k with
  | zero =>
    have hne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [pochhammerC, hne]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [pochhammerC, Finset.prod_range_succ, ← pochhammerC, ih hk']
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hfac : (Nat.factorial (n - k) : ℂ) =
        (((n - (k + 1)) + 1 : ℕ) : ℂ) * (Nat.factorial (n - (k + 1)) : ℂ) := by
      rw [hsub, Nat.factorial_succ, Nat.cast_mul]
    have hne1 : (Nat.factorial (n - (k + 1)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (((n - (k + 1)) + 1 : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hdiff : -(n : ℂ) + (k : ℂ) = -(((n - (k + 1)) + 1 : ℕ) : ℂ) := by
      have : (n : ℕ) = k + ((n - (k + 1)) + 1) := by omega
      have hcast : (n : ℂ) = (k : ℂ) + (((n - (k + 1)) + 1 : ℕ) : ℂ) := by exact_mod_cast this
      linear_combination -hcast
    rw [hfac, hdiff, pow_succ]
    field_simp [hne1, hne2]

private lemma pochhammerC_neg_sub {s : ℝ} (hs : 0 < s) (n k : ℕ) (hk : k ≤ n) :
    pochhammerC (-(n : ℂ) - (s : ℂ)) k =
      (-1 : ℂ) ^ k *
        (Complex.Gamma ((n : ℂ) + (s : ℂ) + 1) /
          Complex.Gamma (((n - k : ℕ) : ℂ) + (s : ℂ) + 1)) := by
  induction k with
  | zero =>
    have hre : 0 < ((n : ℂ) + (s : ℂ) + 1).re := by simp; linarith
    have hg : Complex.Gamma ((n : ℂ) + (s : ℂ) + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos hre
    simp [pochhammerC, hg]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [pochhammerC, Finset.prod_range_succ, ← pochhammerC, ih hk']
    have hsub : ((n - k : ℕ) : ℂ) + (s : ℂ) + 1 =
        (((n - (k + 1) : ℕ) : ℂ) + (s : ℂ) + 1) + 1 := by
      have : n - k = (n - (k + 1)) + 1 := by omega
      rw [this]; push_cast; ring
    have hre1 : 0 < ((((n - (k + 1) : ℕ) : ℂ) + (s : ℂ) + 1)).re := by simp; linarith
    have hne1 : (((n - (k + 1) : ℕ) : ℂ) + (s : ℂ) + 1) ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at hre1; exact lt_irrefl 0 hre1
    have hg1 : Complex.Gamma (((n - (k + 1) : ℕ) : ℂ) + (s : ℂ) + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos hre1
    have hdiff : -(n : ℂ) - (s : ℂ) + (k : ℂ) =
        -((((n - (k + 1) : ℕ) : ℂ) + (s : ℂ) + 1)) := by
      have : n = k + ((n - (k + 1)) + 1) := by omega
      have hcast : (n : ℂ) = (k : ℂ) + ((((n - (k + 1) : ℕ) : ℂ) + 1)) := by exact_mod_cast this
      linear_combination -hcast
    rw [hsub, Complex.Gamma_add_one _ hne1, hdiff, pow_succ]
    field_simp [hne1, hg1]

private lemma hypF_eq_beta_integral {s : ℝ} (hs : 0 < s) (n : ℕ) (z : ℂ) :
    Complex.betaIntegral (s : ℂ) ((n : ℂ) + (s : ℂ) + 1) * hypF s n z =
      ∫ t in (0 : ℝ)..1,
        ((t : ℂ) ^ ((s : ℂ) - 1) * (1 - (t : ℂ)) ^ (s : ℂ)) *
          (1 - (t : ℂ) + (t : ℂ) * z) ^ n := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      Complex.betaIntegral (s : ℂ) ((n : ℂ) + (s : ℂ) + 1) *
        ((pochhammerC (s : ℂ) k * pochhammerC (-(n : ℂ)) k) /
          (pochhammerC (-(n : ℂ) - (s : ℂ)) k * (Nat.factorial k : ℂ)) * z ^ k) =
        (Nat.choose n k : ℂ) * z ^ k *
          Complex.betaIntegral ((s : ℂ) + (k : ℂ)) (((n - k : ℕ) : ℂ) + (s : ℂ) + 1) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have ha : ∀ j : ℕ, (s : ℂ) + (j : ℂ) ≠ 0 := fun j h => by
      have := congrArg Complex.re h
      simp at this
      linarith
    rw [pochhammerC_eq_Gamma_div ha k, pochhammerC_neg_nat n k hkn,
      pochhammerC_neg_sub hs n k hkn]
    have hs_re : 0 < (s : ℂ).re := by simp [hs]
    have hns_re : 0 < ((n : ℂ) + (s : ℂ) + 1).re := by simp; linarith
    have hsk_re : 0 < ((s : ℂ) + (k : ℂ)).re := by simp; linarith
    have hnk_re : 0 < (((n - k : ℕ) : ℂ) + (s : ℂ) + 1).re := by simp; linarith
    have hsum_eq : ((s : ℂ) + (k : ℂ)) + (((n - k : ℕ) : ℂ) + (s : ℂ) + 1) =
        (s : ℂ) + ((n : ℂ) + (s : ℂ) + 1) := by
      have : (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast Nat.add_sub_of_le hkn
      linear_combination this
    have htot_re : 0 < ((s : ℂ) + ((n : ℂ) + (s : ℂ) + 1)).re := by simp; linarith
    have hB1 : Complex.betaIntegral (s : ℂ) ((n : ℂ) + (s : ℂ) + 1) =
        Complex.Gamma (s : ℂ) * Complex.Gamma ((n : ℂ) + (s : ℂ) + 1) /
          Complex.Gamma ((s : ℂ) + ((n : ℂ) + (s : ℂ) + 1)) := by
      have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hs_re hns_re
      have hg := Complex.Gamma_ne_zero_of_re_pos htot_re
      exact eq_div_of_mul_eq hg (by rw [mul_comm, h])
    have hB2 : Complex.betaIntegral ((s : ℂ) + (k : ℂ)) (((n - k : ℕ) : ℂ) + (s : ℂ) + 1) =
        Complex.Gamma ((s : ℂ) + (k : ℂ)) * Complex.Gamma (((n - k : ℕ) : ℂ) + (s : ℂ) + 1) /
          Complex.Gamma ((s : ℂ) + ((n : ℂ) + (s : ℂ) + 1)) := by
      have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hsk_re hnk_re
      rw [hsum_eq] at h
      have hg := Complex.Gamma_ne_zero_of_re_pos htot_re
      exact eq_div_of_mul_eq hg (by rw [mul_comm, h])
    rw [hB1, hB2]
    have hchoose : (Nat.choose n k : ℂ) =
        (Nat.factorial n : ℂ) / ((Nat.factorial k : ℂ) * (Nat.factorial (n - k) : ℂ)) := by
      have hnat : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
        rw [← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial hkn
      have h1 : (Nat.choose n k : ℂ) * ((Nat.factorial k : ℂ) * (Nat.factorial (n - k) : ℂ)) =
          (Nat.factorial n : ℂ) := by
        exact_mod_cast hnat
      have hne : (Nat.factorial k : ℂ) * (Nat.factorial (n - k) : ℂ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      exact eq_div_of_mul_eq hne h1
    rw [hchoose]
    have hg_s : Complex.Gamma (s : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_re
    have hg_ns : Complex.Gamma ((n : ℂ) + (s : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hns_re
    have hg_nk : Complex.Gamma (((n - k : ℕ) : ℂ) + (s : ℂ) + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos hnk_re
    have hg_tot : Complex.Gamma ((s : ℂ) + ((n : ℂ) + (s : ℂ) + 1)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos htot_re
    have hfk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfnk : (Nat.factorial (n - k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1 : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [hg_s, hg_ns, hg_nk, hg_tot, hfk, hfnk, hm1]
  rw [hypF, Finset.mul_sum, Finset.sum_congr rfl hterm]
  have hint_each : ∀ k ∈ Finset.range (n + 1),
      IntervalIntegrable
        (fun t : ℝ => (Nat.choose n k : ℂ) * z ^ k *
          ((t : ℂ) ^ (((s : ℂ) + (k : ℂ)) - 1) *
            (1 - (t : ℂ)) ^ ((((n - k : ℕ) : ℂ) + (s : ℂ) + 1) - 1)))
        volume 0 1 := by
    intro k _
    refine (Complex.betaIntegral_convergent ?_ ?_).const_mul _
    · simp; linarith
    · simp; linarith
  have hsum_int :
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * z ^ k *
          Complex.betaIntegral ((s : ℂ) + (k : ℂ)) (((n - k : ℕ) : ℂ) + (s : ℂ) + 1) =
      ∫ t in (0 : ℝ)..1,
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) * z ^ k *
            ((t : ℂ) ^ (((s : ℂ) + (k : ℂ)) - 1) *
              (1 - (t : ℂ)) ^ ((((n - k : ℕ) : ℂ) + (s : ℂ) + 1) - 1)) := by
    rw [intervalIntegral.integral_finsetSum hint_each]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, Complex.betaIntegral]
  rw [hsum_int]
  refine intervalIntegral.integral_congr_ae ?_
  have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [hne1] with t ht1 hmem
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
  have ht0 : 0 < t := hmem.1
  have ht_lt1 : t < 1 := lt_of_le_of_ne hmem.2 ht1
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1tC : (1 - (t : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht_lt1).ne'
  have hbin : (1 - (t : ℂ) + (t : ℂ) * z) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ((t : ℂ) * z) ^ k * (1 - (t : ℂ)) ^ (n - k) * (Nat.choose n k : ℂ) := by
    rw [add_comm (1 - (t : ℂ)) ((t : ℂ) * z), add_pow]
  rw [hbin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (t : ℂ) ^ (((s : ℂ) + (k : ℂ)) - 1) = (t : ℂ) ^ ((s : ℂ) - 1) * (t : ℂ) ^ k := by
    rw [show ((s : ℂ) + (k : ℂ)) - 1 = ((s : ℂ) - 1) + (k : ℂ) by ring,
      Complex.cpow_add _ _ htC, Complex.cpow_natCast]
  have h2 : (1 - (t : ℂ)) ^ ((((n - k : ℕ) : ℂ) + (s : ℂ) + 1) - 1) =
      (1 - (t : ℂ)) ^ (s : ℂ) * (1 - (t : ℂ)) ^ (n - k) := by
    rw [show (((n - k : ℕ) : ℂ) + (s : ℂ) + 1) - 1 = (s : ℂ) + ((n - k : ℕ) : ℂ) by ring,
      Complex.cpow_add _ _ h1tC, Complex.cpow_natCast]
  rw [h1, h2, mul_pow]
  ring

private lemma prod_add_eq_Gamma_div {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), (a + (j : ℝ)) = Real.Gamma (a + (n : ℝ) + 1) / Real.Gamma a := by
  induction n with
  | zero =>
    have hg : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    simp [Real.Gamma_add_one ha.ne', hg]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hadd : a + ((n + 1 : ℕ) : ℝ) + 1 = (a + (n : ℝ) + 1) + 1 := by push_cast; ring
    have hpos : a + (n : ℝ) + 1 ≠ 0 := by positivity
    rw [hadd, Real.Gamma_add_one hpos]
    push_cast
    ring

private lemma tendsto_beta_norm {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ =>
      Complex.ofReal ((n : ℝ) ^ (-s)) / Complex.betaIntegral (s : ℂ) ((n : ℂ) + (s : ℂ) + 1))
      atTop (nhds ((Complex.Gamma (s : ℂ))⁻¹)) := by
  have hseq1 : Tendsto (Real.GammaSeq s) atTop (nhds (Real.Gamma s)) :=
    Real.GammaSeq_tendsto_Gamma s
  have hseq2 : Tendsto (Real.GammaSeq (2 * s)) atTop (nhds (Real.Gamma (2 * s))) :=
    Real.GammaSeq_tendsto_Gamma (2 * s)
  have hg1_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  have hg2_pos : 0 < Real.Gamma (2 * s) := Real.Gamma_pos_of_pos (by linarith)
  have hratio : Tendsto (fun n : ℕ =>
      Real.GammaSeq s n / Real.GammaSeq (2 * s) n * (Real.Gamma (2 * s) / (Real.Gamma s) ^ 2))
      atTop (nhds ((Real.Gamma s)⁻¹)) := by
    have h1 := (hseq1.div hseq2 hg2_pos.ne').mul_const (Real.Gamma (2 * s) / (Real.Gamma s) ^ 2)
    have hlim : Real.Gamma s / Real.Gamma (2 * s) * (Real.Gamma (2 * s) / (Real.Gamma s) ^ 2) =
        (Real.Gamma s)⁻¹ := by
      field_simp [hg1_pos.ne', hg2_pos.ne']
    rwa [hlim] at h1
  have hreal : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (-s) * Real.Gamma ((n : ℝ) + 2 * s + 1) /
        (Real.Gamma s * Real.Gamma ((n : ℝ) + s + 1)))
      atTop (nhds ((Real.Gamma s)⁻¹)) := by
    refine hratio.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hgs1 : Real.GammaSeq s n =
        (n : ℝ) ^ s * (Nat.factorial n : ℝ) * Real.Gamma s / Real.Gamma ((n : ℝ) + s + 1) := by
      rw [Real.GammaSeq, prod_add_eq_Gamma_div hs n]
      have harg : s + (n : ℝ) + 1 = (n : ℝ) + s + 1 := by ring
      rw [harg]
      field_simp [hg1_pos.ne']
    have hgs2 : Real.GammaSeq (2 * s) n =
        (n : ℝ) ^ (2 * s) * (Nat.factorial n : ℝ) * Real.Gamma (2 * s) /
          Real.Gamma ((n : ℝ) + 2 * s + 1) := by
      rw [Real.GammaSeq, prod_add_eq_Gamma_div (by linarith : 0 < 2 * s) n]
      have harg : 2 * s + (n : ℝ) + 1 = (n : ℝ) + 2 * s + 1 := by ring
      rw [harg]
      field_simp [hg2_pos.ne']
    rw [hgs1, hgs2]
    have hpow : (n : ℝ) ^ s / (n : ℝ) ^ (2 * s) = (n : ℝ) ^ (-s) := by
      rw [← Real.rpow_sub hn_pos]
      congr 1; ring
    have hgn1 : Real.Gamma ((n : ℝ) + s + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hgn2 : Real.Gamma ((n : ℝ) + 2 * s + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hns_ne : (n : ℝ) ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    calc ((n : ℝ) ^ s * ↑n.factorial * Real.Gamma s / Real.Gamma (↑n + s + 1)) /
            ((n : ℝ) ^ (2 * s) * ↑n.factorial * Real.Gamma (2 * s) /
              Real.Gamma (↑n + 2 * s + 1)) *
            (Real.Gamma (2 * s) / Real.Gamma s ^ 2)
        = ((n : ℝ) ^ s / (n : ℝ) ^ (2 * s)) *
            (Real.Gamma (↑n + 2 * s + 1) / (Real.Gamma s * Real.Gamma (↑n + s + 1))) := by
          field_simp [hfac, hg1_pos.ne', hg2_pos.ne', hgn1, hgn2, hns_ne]
      _ = (n : ℝ) ^ (-s) * Real.Gamma (↑n + 2 * s + 1) /
            (Real.Gamma s * Real.Gamma (↑n + s + 1)) := by
          rw [hpow, mul_div_assoc]
  have hC : Tendsto (fun n : ℕ =>
      Complex.ofReal ((n : ℝ) ^ (-s) * Real.Gamma ((n : ℝ) + 2 * s + 1) /
        (Real.Gamma s * Real.Gamma ((n : ℝ) + s + 1))))
      atTop (nhds (Complex.ofReal ((Real.Gamma s)⁻¹))) :=
    (Complex.continuous_ofReal.tendsto _).comp hreal
  rw [Complex.ofReal_inv, ← Complex.Gamma_ofReal] at hC
  refine hC.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n _
  have hs_re : 0 < (s : ℂ).re := by simp [hs]
  have hns_re : 0 < ((n : ℂ) + (s : ℂ) + 1).re := by simp; linarith
  have htot_re : 0 < ((s : ℂ) + ((n : ℂ) + (s : ℂ) + 1)).re := by simp; linarith
  have hB : Complex.betaIntegral (s : ℂ) ((n : ℂ) + (s : ℂ) + 1) =
      Complex.Gamma (s : ℂ) * Complex.Gamma ((n : ℂ) + (s : ℂ) + 1) /
        Complex.Gamma ((s : ℂ) + ((n : ℂ) + (s : ℂ) + 1)) := by
    have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hs_re hns_re
    have hg := Complex.Gamma_ne_zero_of_re_pos htot_re
    exact eq_div_of_mul_eq hg (by rw [mul_comm, h])
  rw [hB]
  have harg1 : (((n : ℝ) + s + 1 : ℝ) : ℂ) = (n : ℂ) + (s : ℂ) + 1 := by push_cast; ring
  have harg2 : (((n : ℝ) + 2 * s + 1 : ℝ) : ℂ) = (s : ℂ) + ((n : ℂ) + (s : ℂ) + 1) := by
    push_cast; ring
  simp only [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal, harg1, harg2]
  rw [div_div_eq_mul_div]

private lemma integrableOn_rpow_mul_exp_neg_mul {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun u : ℝ => u ^ (a - 1) * Real.exp (-(r * u))) (Set.Ioi 0) volume := by
  have hC := Complex.GammaIntegral_convergent (s := (a : ℂ)) (by simp [ha])
  have hR : IntegrableOn (fun u : ℝ => u ^ (a - 1) * Real.exp (-u)) (Set.Ioi 0) volume := by
    have hnorm : IntegrableOn (fun u : ℝ => ‖Complex.ofReal (Real.exp (-u)) * (u : ℂ) ^ ((a : ℂ) - 1)‖)
        (Set.Ioi 0) volume := hC.norm
    refine IntegrableOn.congr_fun hnorm ?_ measurableSet_Ioi
    intro u hu
    have hu_pos : 0 < u := hu
    simp only [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Complex.sub_re, Complex.ofReal_re,
      Complex.one_re]
    rw [mul_comm]
  have hcomp : IntegrableOn (fun u : ℝ => (r * u) ^ (a - 1) * Real.exp (-(r * u)))
      (Set.Ioi 0) volume :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (f := fun u : ℝ => u ^ (a - 1) * Real.exp (-u)) (c := 0) hr).mpr (by simpa using hR)
  have hscaled : IntegrableOn (fun u : ℝ => r ^ (-(a - 1)) * ((r * u) ^ (a - 1) * Real.exp (-(r * u))))
      (Set.Ioi 0) volume := hcomp.const_mul (r ^ (-(a - 1)))
  refine IntegrableOn.congr_fun hscaled ?_ measurableSet_Ioi
  intro u hu
  have hu_pos : 0 < u := hu
  dsimp only
  rw [Real.mul_rpow hr.le hu_pos.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hr, neg_add_cancel,
    Real.rpow_zero, one_mul]

private lemma laplace_gamma_integral {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : 0 < w.re) :
    ∫ u in Set.Ioi (0 : ℝ), Complex.ofReal (u ^ (s - 1)) * Complex.exp (-w * (u : ℂ)) =
      Complex.Gamma (s : ℂ) * w ^ (-(s : ℂ)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    show 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      rw [hb']; linarith
    · nlinarith
  let F : ℂ → ℂ := fun z =>
    ∫ u in Set.Ioi (0 : ℝ), Complex.ofReal (u ^ (s - 1)) * Complex.exp (-z * (u : ℂ))
  let G : ℂ → ℂ := fun z => Complex.Gamma (s : ℂ) * z ^ (-(s : ℂ))
  have hG_diff : DifferentiableOn ℂ G U := by
    intro z hz
    have hslit : z ∈ Complex.slitPlane := Or.inl hz
    exact ((hasDerivAt_id z).cpow_const hslit).differentiableAt.const_mul _ |>.differentiableWithinAt
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z₀ hz₀
    have hz₀' : 0 < z₀.re := hz₀
    let r : ℝ := z₀.re / 2
    have hr : 0 < r := half_pos hz₀'
    have hball_mem : Metric.ball z₀ r ∈ nhds z₀ := Metric.ball_mem_nhds z₀ hr
    let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
    let f : ℂ → ℝ → ℂ := fun z u => Complex.ofReal (u ^ (s - 1)) * Complex.exp (-z * (u : ℂ))
    let f' : ℂ → ℝ → ℂ := fun z u => -Complex.ofReal (u ^ s) * Complex.exp (-z * (u : ℂ))
    let bound : ℝ → ℝ := fun u => u ^ s * Real.exp (-(r * u))
    have hbound_int : Integrable bound μ := by
      have h := integrableOn_rpow_mul_exp_neg_mul (a := s + 1) (by linarith) hr
      have h' : IntegrableOn bound (Set.Ioi 0) volume := by simpa [bound, add_sub_cancel_right] using h
      exact h'
    have hf_meas : ∀ᶠ z in nhds z₀, AEStronglyMeasurable (f z) μ := by
      refine Filter.Eventually.of_forall fun z => ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hc1 : ContinuousOn (fun u : ℝ => Complex.ofReal (u ^ (s - 1))) (Set.Ioi 0) :=
        Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.rpow_const fun u hu => Or.inl (ne_of_gt hu))
      have hc2 : ContinuousOn (fun u : ℝ => Complex.exp (-z * (u : ℂ))) (Set.Ioi 0) :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      exact hc1.mul hc2
    have hf_int : Integrable (f z₀) μ := by
      refine (integrableOn_rpow_mul_exp_neg_mul hs hz₀').mono' (hf_meas.self_of_nhds) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      simp only [f, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (Real.rpow_nonneg hu_pos.le _), Complex.norm_exp, neg_mul, Complex.neg_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact le_rfl
    have hf'_meas : AEStronglyMeasurable (f' z₀) μ := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hc1 : ContinuousOn (fun u : ℝ => -Complex.ofReal (u ^ s)) (Set.Ioi 0) :=
        (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.rpow_const fun u hu => Or.inl (ne_of_gt hu))).neg
      have hc2 : ContinuousOn (fun u : ℝ => Complex.exp (-z₀ * (u : ℂ))) (Set.Ioi 0) :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      exact hc1.mul hc2
    have hbound : ∀ᵐ u ∂μ, ∀ z ∈ Metric.ball z₀ r, ‖f' z u‖ ≤ bound u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
      have hu_pos : 0 < u := hu
      have hz_re : r < z.re := by
        have hdist : ‖z - z₀‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hz
        have hre_le : z₀.re - z.re ≤ ‖z - z₀‖ := by
          have h1 : -(z.re - z₀.re) ≤ |z.re - z₀.re| := neg_le_abs _
          have h2 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
          linarith
        dsimp only [r] at hdist ⊢
        linarith
      simp only [f', bound, norm_neg, Complex.norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _), Complex.norm_exp,
        neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hu_pos.le _)
      nlinarith
    have hderiv : ∀ᵐ u ∂μ, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (fun w => f w u) (f' z u) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z _
      have hu_pos : 0 < u := hu
      have h1 : HasDerivAt (fun w : ℂ => -w * (u : ℂ)) (-(u : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (u : ℂ)
      have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-w * (u : ℂ)))
          (Complex.exp (-z * (u : ℂ)) * -(u : ℂ)) z := h1.cexp
      have h3 := h2.const_mul (Complex.ofReal (u ^ (s - 1)))
      have heq : Complex.ofReal (u ^ (s - 1)) * (Complex.exp (-z * (u : ℂ)) * -(u : ℂ)) =
          f' z u := by
        have hrpow : u ^ (s - 1) * u = u ^ s := by
          rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel]
        simp only [f']
        calc Complex.ofReal (u ^ (s - 1)) * (Complex.exp (-z * (u : ℂ)) * -(u : ℂ))
            = -Complex.ofReal (u ^ (s - 1) * u) * Complex.exp (-z * (u : ℂ)) := by
              rw [Complex.ofReal_mul]; ring
          _ = -Complex.ofReal (u ^ s) * Complex.exp (-z * (u : ℂ)) := by rw [hrpow]
      rwa [heq] at h3
    have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_mem hf_meas hf_int
      hf'_meas hbound hbound_int hderiv
    exact hhd.2.differentiableAt.differentiableWithinAt
  have hF_ana : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hG_ana : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have heq_pos : ∀ x : ℝ, 0 < x → F (x : ℂ) = G (x : ℂ) := by
    intro x hx
    have h1 := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (s : ℂ)) (by simp [hs]) hx
    have hlhs : F (x : ℂ) = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((s : ℂ) - 1) *
        Complex.exp (-((x : ℂ) * (t : ℂ))) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < t := ht
      rw [Complex.ofReal_cpow ht_pos.le, Complex.ofReal_sub, Complex.ofReal_one, neg_mul]
    rw [hlhs, h1]
    simp only [G]
    rw [one_div, ← Complex.ofReal_inv, ← Complex.ofReal_cpow (inv_pos.mpr hx).le,
      Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, Complex.ofReal_cpow hx.le,
      Complex.ofReal_neg, mul_comm]
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ z in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, F z = G z := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin] at hS
    rcases hS with ⟨T, hT_open, h1T, hTS⟩
    rcases Metric.isOpen_iff.mp hT_open 1 h1T with ⟨ε, hε, hball⟩
    have hx_pos : 0 < 1 + ε / 2 := by linarith
    have hx_ne : ((1 + ε / 2 : ℝ) : ℂ) ≠ 1 := by
      intro hc
      have : (1 + ε / 2 : ℝ) = 1 := by exact_mod_cast hc
      linarith
    have hx_ball : ((1 + ε / 2 : ℝ) : ℂ) ∈ Metric.ball (1 : ℂ) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : ((1 + ε / 2 : ℝ) : ℂ) - 1 = Complex.ofReal (ε / 2) := by
        push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    exact ⟨((1 + ε / 2 : ℝ) : ℂ), hTS ⟨hball hx_ball, hx_ne⟩, heq_pos (1 + ε / 2) hx_pos⟩
  exact hF_ana.eqOn_of_preconnected_of_frequently_eq hG_ana hU_conn h1_mem hfreq hw

private lemma norm_one_sub_add_mul_exp_le {θ t : ℝ} (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    ‖1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤
      Real.exp (-t * (1 - t) * (1 - Real.cos θ)) := by
  have hsq : ‖1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      1 - 2 * t * (1 - t) * (1 - Real.cos θ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re =
        1 - t + t * Real.cos θ := by
      simp [exp_I_mul_re]
    have him : (1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im =
        t * Real.sin θ := by
      simp [exp_I_mul_im]
    rw [hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination t ^ 2 * hsc
  have hle : 1 - 2 * t * (1 - t) * (1 - Real.cos θ) ≤
      (Real.exp (-t * (1 - t) * (1 - Real.cos θ))) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have := Real.add_one_le_exp (-2 * t * (1 - t) * (1 - Real.cos θ))
    have hring : (2 : ℕ) * (-t * (1 - t) * (1 - Real.cos θ)) =
        -2 * t * (1 - t) * (1 - Real.cos θ) := by push_cast; ring
    rw [hring]
    linarith
  have hsq_le : ‖1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤
      (Real.exp (-t * (1 - t) * (1 - Real.cos θ))) ^ 2 := by linarith
  nlinarith [norm_nonneg (1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))),
    Real.exp_pos (-t * (1 - t) * (1 - Real.cos θ))]

private lemma one_sub_cos_pos_of_exp_ne_one {θ : ℝ}
    (hθ : Complex.exp (Complex.I * (θ : ℂ)) ≠ 1) : 0 < 1 - Real.cos θ := by
  have hle : Real.cos θ ≤ 1 := Real.cos_le_one θ
  rcases eq_or_lt_of_le hle with h1 | hlt
  · exfalso
    have hsin : Real.sin θ = 0 := by
      have := Real.sin_sq_add_cos_sq θ
      nlinarith
    apply hθ
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h1, hsin]
    simp
  · linarith

private lemma tendsto_first_half {s : ℝ} (hs : 0 < s) {θ : ℝ}
    (hθ : Complex.exp (Complex.I * (θ : ℂ)) ≠ 1) :
    Tendsto (fun n : ℕ =>
      Complex.ofReal ((n : ℝ) ^ s) * ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        ((t : ℂ) ^ ((s : ℂ) - 1) * (1 - (t : ℂ)) ^ (s : ℂ)) *
          (1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n)
      atTop
      (nhds (Complex.Gamma (s : ℂ) *
        (1 - Complex.exp (Complex.I * (θ : ℂ))) ^ (-(s : ℂ)))) := by
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  let w : ℂ := 1 - z
  have hw_re : 0 < w.re := by
    have hre : w.re = 1 - Real.cos θ := by simp [w, z, exp_I_mul_re]
    rw [hre]
    exact one_sub_cos_pos_of_exp_ne_one hθ
  let c : ℝ := w.re / 2
  have hc : 0 < c := half_pos hw_re
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℕ → ℝ → ℂ := fun n u =>
    if u ≤ (n : ℝ) / 2 then
      Complex.ofReal (u ^ (s - 1)) * Complex.ofReal ((1 - u / (n : ℝ)) ^ s) *
        (1 - ((u : ℂ) / (n : ℂ)) * w) ^ n
    else 0
  let F_lim : ℝ → ℂ := fun u => Complex.ofReal (u ^ (s - 1)) * Complex.exp (-w * (u : ℂ))
  let bound : ℝ → ℝ := fun u => u ^ (s - 1) * Real.exp (-(c * u))
  have hbound_int : Integrable bound μ := integrableOn_rpow_mul_exp_neg_mul hs hc
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := by
    intro n
    have h1 : AEStronglyMeasurable (fun u : ℝ =>
        Complex.ofReal (u ^ (s - 1)) * Complex.ofReal ((1 - u / (n : ℝ)) ^ s) *
          (1 - ((u : ℂ) / (n : ℂ)) * w) ^ n) μ := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hc1 : ContinuousOn (fun u : ℝ => Complex.ofReal (u ^ (s - 1))) (Set.Ioi 0) :=
        Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.rpow_const fun u hu => Or.inl (ne_of_gt hu))
      have hc2 : ContinuousOn (fun u : ℝ => Complex.ofReal ((1 - u / (n : ℝ)) ^ s)) (Set.Ioi 0) :=
        Complex.continuous_ofReal.comp_continuousOn
          ((continuous_const.sub (continuous_id.div_const _)).rpow_const
            (fun _ => Or.inr hs.le)).continuousOn
      have hc3 : ContinuousOn (fun u : ℝ => (1 - ((u : ℂ) / (n : ℂ)) * w) ^ n) (Set.Ioi 0) := by
        fun_prop
      exact (hc1.mul hc2).mul hc3
    have hEq : F n = (Set.Iic ((n : ℝ) / 2)).indicator (fun u : ℝ =>
        Complex.ofReal (u ^ (s - 1)) * Complex.ofReal ((1 - u / (n : ℝ)) ^ s) *
          (1 - ((u : ℂ) / (n : ℂ)) * w) ^ n) := by
      ext u; simp [F, Set.indicator, Set.mem_Iic]
    rw [hEq]
    exact h1.indicator measurableSet_Iic
  have hF_bound : ∀ n : ℕ, ∀ᵐ u ∂μ, ‖F n u‖ ≤ bound u := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    simp only [F, bound]
    split_ifs with hle
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      set t : ℝ := u / (n : ℝ)
      have ht0 : 0 ≤ t := div_nonneg hu_pos.le hn_pos.le
      have ht_half : t ≤ 1 / 2 := by
        rw [div_le_iff₀ hn_pos]; linarith
      have ht1 : t ≤ 1 := by linarith
      have h1t_le : (1 - t) ^ s ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hs.le
      have h1t_nn : 0 ≤ (1 - t) ^ s := Real.rpow_nonneg (by linarith) s
      have hnorm_base : ‖1 - ((u : ℂ) / (n : ℂ)) * w‖ ≤ Real.exp (-(c * t)) := by
        have heq : 1 - ((u : ℂ) / (n : ℂ)) * w =
            1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
          simp only [t, w, z, Complex.ofReal_div, Complex.ofReal_natCast]; ring
        rw [heq]
        refine (norm_one_sub_add_mul_exp_le ht0 ht1).trans (Real.exp_le_exp.mpr ?_)
        have hre : w.re = 1 - Real.cos θ := by simp [w, z, exp_I_mul_re]
        rw [← hre]
        have hc_def : c = w.re / 2 := rfl
        rw [hc_def]
        have hnn : 0 ≤ t * (1 / 2 - t) * w.re :=
          mul_nonneg (mul_nonneg ht0 (by linarith)) hw_re.le
        linarith
      have hnorm_pow : ‖(1 - ((u : ℂ) / (n : ℂ)) * w) ^ n‖ ≤ Real.exp (-(c * u)) := by
        rw [norm_pow]
        calc ‖1 - ((u : ℂ) / (n : ℂ)) * w‖ ^ n
            ≤ (Real.exp (-(c * t))) ^ n := pow_le_pow_left₀ (norm_nonneg _) hnorm_base n
          _ = Real.exp ((n : ℝ) * -(c * t)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-(c * u)) := by
              congr 1; simp only [t]; field_simp [hn_pos.ne']
      simp only [Complex.norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _), Real.norm_of_nonneg h1t_nn]
      calc u ^ (s - 1) * (1 - t) ^ s * ‖(1 - ((u : ℂ) / (n : ℂ)) * w) ^ n‖
          ≤ u ^ (s - 1) * 1 * Real.exp (-(c * u)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1t_le (Real.rpow_nonneg hu_pos.le _))
              hnorm_pow (norm_nonneg _) (by positivity)
        _ = u ^ (s - 1) * Real.exp (-(c * u)) := by ring
    · rw [norm_zero]
      exact mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.exp_pos _).le
  have hF_lim : ∀ᵐ u ∂μ, Tendsto (fun n => F n u) atTop (nhds (F_lim u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h1 : Tendsto (fun n : ℕ => Complex.ofReal ((1 - u / (n : ℝ)) ^ s)) atTop (nhds 1) := by
      have hdiv : Tendsto (fun n : ℕ => u / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsub : Tendsto (fun n : ℕ => 1 - u / (n : ℝ)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hdiv
      rw [sub_zero] at hsub
      have hrp : Tendsto (fun n : ℕ => (1 - u / (n : ℝ)) ^ s) atTop (nhds ((1 : ℝ) ^ s)) :=
        (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp hsub
      rw [Real.one_rpow] at hrp
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hrp
    have h2 : Tendsto (fun n : ℕ => (1 - ((u : ℂ) / (n : ℂ)) * w) ^ n) atTop
        (nhds (Complex.exp (-w * (u : ℂ)))) := by
      have hexp := Complex.tendsto_one_add_div_pow_exp (-w * (u : ℂ))
      refine hexp.congr fun n => ?_
      congr 1
      ring
    have hprod : Tendsto (fun n : ℕ =>
        Complex.ofReal (u ^ (s - 1)) * Complex.ofReal ((1 - u / (n : ℝ)) ^ s) *
          (1 - ((u : ℂ) / (n : ℂ)) * w) ^ n)
        atTop (nhds (F_lim u)) := by
      simpa [F_lim] using (tendsto_const_nhds.mul h1).mul h2
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (2 * u))] with n hn
    have hle : u ≤ (n : ℝ) / 2 := by
      have hceil : 2 * u ≤ (n : ℝ) := (Nat.le_ceil (2 * u)).trans (by exact_mod_cast hn)
      linarith
    simp [F, hle]
  have hdct : Tendsto (fun n => ∫ u in Set.Ioi (0 : ℝ), F n u) atTop
      (nhds (∫ u in Set.Ioi (0 : ℝ), F_lim u)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  rw [laplace_gamma_integral hs hw_re] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhalf_nn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  have hind : ∫ u in Set.Ioi (0 : ℝ), F n u =
      ∫ u in (0 : ℝ)..((n : ℝ) / 2),
        Complex.ofReal (u ^ (s - 1)) * Complex.ofReal ((1 - u / (n : ℝ)) ^ s) *
          (1 - ((u : ℂ) / (n : ℂ)) * w) ^ n := by
    rw [intervalIntegral.integral_of_le hhalf_nn]
    have hset : Set.Ioc (0 : ℝ) ((n : ℝ) / 2) = Set.Ioi (0 : ℝ) ∩ Set.Iic ((n : ℝ) / 2) := rfl
    rw [hset, ← MeasureTheory.setIntegral_indicator measurableSet_Iic]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp [F, Set.indicator, Set.mem_Iic]
  rw [hind]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ =>
      ((t : ℂ) ^ ((s : ℂ) - 1) * (1 - (t : ℂ)) ^ (s : ℂ)) *
        (1 - (t : ℂ) + (t : ℂ) * z) ^ n)
    (a := (0 : ℝ)) (b := ((n : ℝ) / 2)) (c := (n : ℝ)⁻¹) (inv_ne_zero hn_pos.ne')
  simp only [mul_zero] at hcomp
  have hinv_half : (n : ℝ)⁻¹ * ((n : ℝ) / 2) = 1 / 2 := by field_simp [hn_pos.ne']
  rw [hinv_half, inv_inv] at hcomp
  have hscale :
      Complex.ofReal ((n : ℝ) ^ s) * ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        ((t : ℂ) ^ ((s : ℂ) - 1) * (1 - (t : ℂ)) ^ (s : ℂ)) *
          (1 - (t : ℂ) + (t : ℂ) * z) ^ n =
      Complex.ofReal ((n : ℝ) ^ (s - 1)) * ∫ u in (0 : ℝ)..((n : ℝ) / 2),
        ((((n : ℝ)⁻¹ * u : ℝ) : ℂ) ^ ((s : ℂ) - 1) *
          (1 - (((n : ℝ)⁻¹ * u : ℝ) : ℂ)) ^ (s : ℂ)) *
          (1 - (((n : ℝ)⁻¹ * u : ℝ) : ℂ) + (((n : ℝ)⁻¹ * u : ℝ) : ℂ) * z) ^ n := by
    rw [hcomp]
    simp only [Complex.real_smul, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
  rw [hscale, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with u hmem
  rw [Set.uIoc_of_le hhalf_nn] at hmem
  have hu_pos : 0 < u := hmem.1
  have hu_le : u ≤ (n : ℝ) / 2 := hmem.2
  have h1u_pos : 0 < 1 - u / (n : ℝ) := by
    have : u / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
    linarith
  have h1 : (((n : ℝ)⁻¹ * u : ℝ) : ℂ) ^ ((s : ℂ) - 1) =
      (Complex.ofReal ((n : ℝ) ^ (s - 1)))⁻¹ * Complex.ofReal (u ^ (s - 1)) := by
    rw [show (s : ℂ) - 1 = Complex.ofReal (s - 1) by simp,
      ← Complex.ofReal_cpow (by positivity),
      Real.mul_rpow (inv_pos.mpr hn_pos).le hu_pos.le, Real.inv_rpow hn_pos.le,
      Complex.ofReal_mul, Complex.ofReal_inv]
  have h2 : (1 - (((n : ℝ)⁻¹ * u : ℝ) : ℂ)) ^ (s : ℂ) =
      Complex.ofReal ((1 - u / (n : ℝ)) ^ s) := by
    have heq : 1 - (((n : ℝ)⁻¹ * u : ℝ) : ℂ) = Complex.ofReal (1 - u / (n : ℝ)) := by
      rw [div_eq_inv_mul]; push_cast; ring
    rw [heq, ← Complex.ofReal_cpow h1u_pos.le]
  have h3 : 1 - (((n : ℝ)⁻¹ * u : ℝ) : ℂ) + (((n : ℝ)⁻¹ * u : ℝ) : ℂ) * z =
      1 - ((u : ℂ) / (n : ℂ)) * w := by
    simp only [w, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
    ring
  rw [h1, h2, h3]
  have hne : Complex.ofReal ((n : ℝ) ^ (s - 1)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hn_pos _).ne'
  field_simp [hne]

private lemma tendsto_second_half {s : ℝ} (hs : 0 < s) {θ : ℝ}
    (hθ : Complex.exp (Complex.I * (θ : ℂ)) ≠ 1) :
    Tendsto (fun n : ℕ =>
      Complex.ofReal ((n : ℝ) ^ s) * ∫ t in (1 / 2 : ℝ)..1,
        ((t : ℂ) ^ ((s : ℂ) - 1) * (1 - (t : ℂ)) ^ (s : ℂ)) *
          (1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n)
      atTop (nhds 0) := by
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hcos : 0 < 1 - Real.cos θ := one_sub_cos_pos_of_exp_ne_one hθ
  let c : ℝ := (1 - Real.cos θ) / 2
  have hc : 0 < c := half_pos hcos
  let M : ℝ := max 1 ((1 / 2 : ℝ) ^ (s - 1))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C : ℝ := M * (1 / c) ^ (s + 1) * Real.Gamma (s + 1)
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖Complex.ofReal ((n : ℝ) ^ s) * ∫ t in (1 / 2 : ℝ)..1,
        ((t : ℂ) ^ ((s : ℂ) - 1) * (1 - (t : ℂ)) ^ (s : ℂ)) *
          (1 - (t : ℂ) + (t : ℂ) * z) ^ n‖ ≤ C * (n : ℝ)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcn_pos : 0 < c * (n : ℝ) := mul_pos hc hn_pos
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    have hint_le :
        ‖∫ t in (1 / 2 : ℝ)..1,
          ((t : ℂ) ^ ((s : ℂ) - 1) * (1 - (t : ℂ)) ^ (s : ℂ)) *
            (1 - (t : ℂ) + (t : ℂ) * z) ^ n‖ ≤
        ∫ t in (1 / 2 : ℝ)..1,
          M * (1 - t) ^ s * Real.exp (-(c * (n : ℝ) * (1 - t))) := by
      refine (intervalIntegral.norm_integral_le_integral_norm
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans ?_
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
        have hc1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((s : ℂ) - 1)) (Set.Icc (1 / 2) 1) := by
          refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht => ?_
          exact Or.inl (by simp; linarith [ht.1])
        have hc2 : ContinuousOn (fun t : ℝ => (1 - (t : ℂ)) ^ (s : ℂ)) (Set.Icc (1 / 2) 1) := by
          refine ContinuousOn.congr (f := fun t : ℝ => Complex.ofReal ((1 - t) ^ s)) ?_ ?_
          · exact Complex.continuous_ofReal.comp_continuousOn
              ((continuous_const.sub continuous_id).rpow_const
                (fun _ => Or.inr hs.le)).continuousOn
          · intro t ht
            dsimp only
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
              ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2)]
        have hc3 : ContinuousOn (fun t : ℝ => (1 - (t : ℂ) + (t : ℂ) * z) ^ n)
            (Set.Icc (1 / 2) 1) := by
          fun_prop
        exact ((hc1.mul hc2).mul hc3).norm
      · refine ContinuousOn.intervalIntegrable ?_
        have h1 : Continuous (fun t : ℝ => M * (1 - t) ^ s * Real.exp (-(c * (n : ℝ) * (1 - t)))) := by
          refine (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
            (fun _ => Or.inr hs.le))).mul ?_
          fun_prop
        exact h1.continuousOn
      · intro t ht
        have ht_half : 1 / 2 ≤ t := ht.1
        have ht1 : t ≤ 1 := ht.2
        have ht_pos : 0 < t := by linarith
        have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        have ht_rpow : t ^ (s - 1) ≤ M := by
          by_cases hs1 : 1 ≤ s
          · have : t ^ (s - 1) ≤ 1 := Real.rpow_le_one ht_pos.le ht1 (by linarith)
            exact this.trans (le_max_left _ _)
          · have : t ^ (s - 1) ≤ (1 / 2 : ℝ) ^ (s - 1) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) ht_half (by linarith)
            exact this.trans (le_max_right _ _)
        have hnorm_t : ‖(t : ℂ) ^ ((s : ℂ) - 1)‖ = t ^ (s - 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
          simp
        have hnorm_1t : ‖(1 - (t : ℂ)) ^ (s : ℂ)‖ = (1 - t) ^ s := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow h1t_nn,
            Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h1t_nn _)]
        have hnorm_pow : ‖(1 - (t : ℂ) + (t : ℂ) * z) ^ n‖ ≤
            Real.exp (-(c * (n : ℝ) * (1 - t))) := by
          rw [norm_pow]
          calc ‖1 - (t : ℂ) + (t : ℂ) * z‖ ^ n
              ≤ (Real.exp (-t * (1 - t) * (1 - Real.cos θ))) ^ n :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_one_sub_add_mul_exp_le ht_pos.le ht1) n
            _ = Real.exp ((n : ℝ) * (-t * (1 - t) * (1 - Real.cos θ))) := by
                rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (-(c * (n : ℝ) * (1 - t))) := by
                refine Real.exp_le_exp.mpr ?_
                have hc_def : c = (1 - Real.cos θ) / 2 := rfl
                rw [hc_def]
                have hprod : 0 ≤ (n : ℝ) * (1 - t) * ((t - 1 / 2) * (1 - Real.cos θ)) :=
                  mul_nonneg (mul_nonneg hn_pos.le h1t_nn) (mul_nonneg (by linarith) hcos.le)
                linarith
        rw [norm_mul, norm_mul, hnorm_t, hnorm_1t]
        exact mul_le_mul (mul_le_mul_of_nonneg_right ht_rpow (Real.rpow_nonneg h1t_nn _))
          hnorm_pow (norm_nonneg _) (by positivity)
    have hcomp : ∫ t in (1 / 2 : ℝ)..1,
        M * (1 - t) ^ s * Real.exp (-(c * (n : ℝ) * (1 - t))) =
      M * ∫ v in (0 : ℝ)..(1 / 2 : ℝ), v ^ s * Real.exp (-(c * (n : ℝ) * v)) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (f := fun v : ℝ => M * v ^ s * Real.exp (-(c * (n : ℝ) * v)))
        (a := (1 / 2 : ℝ)) (b := 1) (d := 1)
      norm_num at hsub
      rw [hsub]
      simp_rw [mul_assoc]
      exact intervalIntegral.integral_const_mul M _
    have htail : ∫ v in (0 : ℝ)..(1 / 2 : ℝ), v ^ s * Real.exp (-(c * (n : ℝ) * v)) ≤
        (1 / (c * (n : ℝ))) ^ (s + 1) * Real.Gamma (s + 1) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hint_ioi := integrableOn_rpow_mul_exp_neg_mul (a := s + 1) (by linarith) hcn_pos
      have hnn : ∀ᵐ v ∂volume.restrict (Set.Ioi (0 : ℝ)),
          0 ≤ v ^ ((s + 1) - 1) * Real.exp (-(c * (n : ℝ) * v)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        exact mul_nonneg (Real.rpow_nonneg (le_of_lt hv) _) (Real.exp_pos _).le
      have hsub : (Set.Ioc (0 : ℝ) (1 / 2) : Set ℝ) ≤ᵐ[volume] Set.Ioi (0 : ℝ) :=
        Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self
      have hmono := MeasureTheory.setIntegral_mono_set hint_ioi hnn hsub
      have heval := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s + 1) (by linarith) hcn_pos
      simpa [add_sub_cancel_right] using hmono.trans heval.le
    have hstep1 :
        ‖∫ t in (1 / 2 : ℝ)..1,
            ((t : ℂ) ^ ((s : ℂ) - 1) * (1 - (t : ℂ)) ^ (s : ℂ)) *
              (1 - (t : ℂ) + (t : ℂ) * z) ^ n‖ ≤
        M * ((1 / (c * (n : ℝ))) ^ (s + 1) * Real.Gamma (s + 1)) := by
      refine hint_le.trans ?_
      rw [hcomp]
      exact mul_le_mul_of_nonneg_left htail hM_pos.le
    have hstep2 :
        (n : ℝ) ^ s * (M * ((1 / (c * (n : ℝ))) ^ (s + 1) * Real.Gamma (s + 1))) =
        C * (n : ℝ)⁻¹ := by
      simp only [C]
      rw [one_div, mul_inv, Real.mul_rpow (inv_pos.mpr hc).le (inv_pos.mpr hn_pos).le,
        Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le, ← one_div]
      have hpow : (n : ℝ) ^ s * (n : ℝ) ^ (-(s + 1)) = (n : ℝ)⁻¹ := by
        rw [← Real.rpow_add hn_pos, show s + -(s + 1) = -1 by ring, Real.rpow_neg_one]
      rw [← hpow]
      ring
    exact (mul_le_mul_of_nonneg_left hstep1 (Real.rpow_nonneg hn_pos.le _)).trans_eq hstep2
  have hzero : Tendsto (fun n : ℕ => C * (n : ℝ)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  exact squeeze_zero_norm' hbound hzero

private lemma norm_one_sub_exp_I_mul (θ : ℝ) :
    ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 - Complex.exp (Complex.I * (θ : ℂ))).re = 1 - Real.cos θ := by
      simp [exp_I_mul_re]
    have him : (1 - Complex.exp (Complex.I * (θ : ℂ))).im = -Real.sin θ := by
      simp [exp_I_mul_im]
    rw [hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at this
      linarith
    have habs : |Real.sin (θ / 2)| ^ 2 = Real.sin (θ / 2) ^ 2 := sq_abs _
    nlinarith
  nlinarith [norm_nonneg (1 - Complex.exp (Complex.I * (θ : ℂ))), abs_nonneg (Real.sin (θ / 2))]

end OMA.S_mo_159719

theorem OMA.solution : type_of% @OMA.S_mo_159719.main := by
  intro s hs θ hθ
  open OMA.S_mo_159719 Filter MeasureTheory in
  have hmain : Tendsto (fun n : ℕ => hypF s n (Complex.exp (Complex.I * (θ : ℂ))))
      atTop (nhds ((1 - Complex.exp (Complex.I * (θ : ℂ))) ^ (-(s : ℂ)))) := by
    have h1 := tendsto_beta_norm hs
    have h2 := (tendsto_first_half hs hθ).add (tendsto_second_half hs hθ)
    rw [add_zero] at h2
    have hprod := h1.mul h2
    have hg_ne : Complex.Gamma (s : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [hs])
    have hlim : (Complex.Gamma (s : ℂ))⁻¹ *
        (Complex.Gamma (s : ℂ) * (1 - Complex.exp (Complex.I * (θ : ℂ))) ^ (-(s : ℂ))) =
        (1 - Complex.exp (Complex.I * (θ : ℂ))) ^ (-(s : ℂ)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hg_ne, one_mul]
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hB_ne : Complex.betaIntegral (s : ℂ) ((n : ℂ) + (s : ℂ) + 1) ≠ 0 := by
      have hs_re : 0 < (s : ℂ).re := by simp [hs]
      have hns_re : 0 < ((n : ℂ) + (s : ℂ) + 1).re := by simp; linarith
      have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hs_re hns_re
      intro h0
      rw [h0, mul_zero] at h
      exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hs_re)
        (Complex.Gamma_ne_zero_of_re_pos hns_re) h
    have hint_eq := hypF_eq_beta_integral hs n (Complex.exp (Complex.I * (θ : ℂ)))
    have hsplit :
        ∫ t in (0 : ℝ)..1,
          ((t : ℂ) ^ ((s : ℂ) - 1) * (1 - (t : ℂ)) ^ (s : ℂ)) *
            (1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n =
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ),
          ((t : ℂ) ^ ((s : ℂ) - 1) * (1 - (t : ℂ)) ^ (s : ℂ)) *
            (1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n) +
        (∫ t in (1 / 2 : ℝ)..1,
          ((t : ℂ) ^ ((s : ℂ) - 1) * (1 - (t : ℂ)) ^ (s : ℂ)) *
            (1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n) := by
      have hint_all : IntervalIntegrable (fun t : ℝ =>
          ((t : ℂ) ^ ((s : ℂ) - 1) * (1 - (t : ℂ)) ^ (s : ℂ)) *
            (1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n) volume 0 1 := by
        have hdom : IntervalIntegrable (fun t : ℝ =>
            (t : ℂ) ^ ((s : ℂ) - 1) * (1 - (t : ℂ)) ^ (((s : ℂ) + 1) - 1)) volume 0 1 :=
          Complex.betaIntegral_convergent (by simp [hs]) (by simp; linarith)
        have hcont : ContinuousOn (fun t : ℝ =>
            (1 - (t : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n) (Set.uIcc 0 1) := by
          fun_prop
        have := hdom.mul_continuousOn hcont
        simpa [add_sub_cancel_right] using this
      have hsub1 : Set.uIcc (0 : ℝ) (1 / 2) ⊆ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc le_rfl (by norm_num)
      have hsub2 : Set.uIcc (1 / 2 : ℝ) 1 ⊆ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc (by norm_num) le_rfl
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set hsub1) (hint_all.mono_set hsub2)).symm
    have hpow_cancel : Complex.ofReal ((n : ℝ) ^ (-s)) * Complex.ofReal ((n : ℝ) ^ s) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    calc (Complex.ofReal ((n : ℝ) ^ (-s)) / Complex.betaIntegral (s : ℂ) ((n : ℂ) + (s : ℂ) + 1)) *
            (Complex.ofReal ((n : ℝ) ^ s) * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), _) +
              Complex.ofReal ((n : ℝ) ^ s) * (∫ t in (1 / 2 : ℝ)..1, _))
        = ((Complex.ofReal ((n : ℝ) ^ (-s)) * Complex.ofReal ((n : ℝ) ^ s)) /
            Complex.betaIntegral (s : ℂ) ((n : ℂ) + (s : ℂ) + 1)) *
            ((∫ t in (0 : ℝ)..(1 / 2 : ℝ), _) + (∫ t in (1 / 2 : ℝ)..1, _)) := by
          ring
      _ = (Complex.betaIntegral (s : ℂ) ((n : ℂ) + (s : ℂ) + 1))⁻¹ *
            (Complex.betaIntegral (s : ℂ) ((n : ℂ) + (s : ℂ) + 1) *
              hypF s n (Complex.exp (Complex.I * (θ : ℂ)))) := by
          rw [hpow_cancel, one_div, ← hsplit, ← hint_eq]
      _ = hypF s n (Complex.exp (Complex.I * (θ : ℂ))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hB_ne, one_mul]
  refine ⟨hmain, ?_⟩
  have hnorm := (continuous_norm.tendsto _).comp hmain
  have hlim_norm : ‖(1 - Complex.exp (Complex.I * (θ : ℂ))) ^ (-(s : ℂ))‖ =
      (2 * |Real.sin (θ / 2)|) ^ (-s) := by
    have hne : 1 - Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := sub_ne_zero.mpr hθ.symm
    rw [Complex.norm_cpow_of_ne_zero hne]
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
      mul_zero, Real.exp_zero, div_one, norm_one_sub_exp_I_mul]
  simpa [Function.comp_def, hlim_norm] using hnorm
