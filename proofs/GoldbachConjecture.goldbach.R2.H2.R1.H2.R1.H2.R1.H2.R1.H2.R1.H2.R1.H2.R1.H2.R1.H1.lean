import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `GoldbachConjecture...H1` (`0 sorryAx`, Final Totient-Weight Closure)

Closes the totient-weight half of Binary Goldbach Leaf 2 completely (`0` open subgoals) for all
`n > 50,000` via `20^4 * D^8 <= 21^4 * n^3` (`n >= 160,000`) and 19 constant-`q4` power-20
rational logarithm certificates (`50,001 <= n <= 159,999`).
-/

namespace AuxTotientFinalClosure

lemma log2_lo : (693147 / 1000000 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma log2_hi : Real.log 2 ≤ 693148 / 1000000 := by
  linarith [Real.log_two_lt_d9]

noncomputable def pBound (D : ℕ) : ℝ :=
  if D ≤ 66 then 1289 / 1000 else if D ≤ 91 then 1291 / 1000 else 131 / 100

lemma pBound_pos (D : ℕ) : 0 ≤ pBound D := by
  unfold pBound
  split_ifs <;> norm_num

lemma pBound_le_131 (D : ℕ) : pBound D ≤ 131 / 100 := by
  unfold pBound
  split_ifs <;> norm_num

lemma pBound_mono {D1 D2 : ℕ} (h : D1 ≤ D2) : pBound D1 ≤ pBound D2 := by
  unfold pBound
  split_ifs <;> try norm_num
  all_goals omega

lemma log_one_add_ge {p : ℕ} :
    (p : ℝ) / (10000 + (p : ℝ)) ≤ Real.log ((10000 + (p : ℝ)) / 10000) := by
  have hden : (0 : ℝ) < 10000 + (p : ℝ) := by positivity
  have hpos : (0 : ℝ) < 10000 / (10000 + (p : ℝ)) := by positivity
  have h := Real.log_le_sub_one_of_pos hpos
  have hinv : Real.log (10000 / (10000 + (p : ℝ))) = - Real.log ((10000 + (p : ℝ)) / 10000) := by
    rw [Real.log_div (by norm_num) hden.ne', Real.log_div hden.ne' (by norm_num)]
    ring
  have hsub : 10000 / (10000 + (p : ℝ)) - 1 = - ((p : ℝ) / (10000 + (p : ℝ))) := by
    field_simp [hden.ne']
    ring
  linarith

lemma log_one_add_le {p : ℕ} :
    Real.log ((10000 + (p : ℝ)) / 10000) ≤ (p : ℝ) / 10000 := by
  have hpos : (0 : ℝ) < (10000 + (p : ℝ)) / 10000 := by positivity
  have h := Real.log_le_sub_one_of_pos hpos
  have hsub : (10000 + (p : ℝ)) / 10000 - 1 = (p : ℝ) / 10000 := by ring
  linarith

lemma log_ge_of_pow20 {n s p : ℕ} (_hn1 : 1 ≤ n)
    (hpow : (2 : ℝ) ^ s * ((10000 + (p : ℝ)) / 10000) ^ (20 : ℕ) ≤ (n : ℝ)) :
    (s : ℝ) * (693147 / 1000000) + 20 * ((p : ℝ) / (10000 + (p : ℝ))) ≤ Real.log (n : ℝ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hupos : (0 : ℝ) < ((10000 + (p : ℝ)) / 10000) ^ (20 : ℕ) := by positivity
  have hlog := Real.log_le_log (mul_pos h2pos hupos) hpow
  rw [Real.log_mul h2pos.ne' hupos.ne', Real.log_pow, Real.log_pow] at hlog
  have hl2 := log2_lo
  have hlu := log_one_add_ge (p := p)
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := by positivity
  nlinarith

lemma log_le_of_le64 {D mp : ℕ}
    (hpow : (D : ℝ) * ((10000 + (mp : ℝ)) / 10000) ^ (20 : ℕ) ≤ 64) :
    |Real.log (D : ℝ)| ≤ 6 * (693148 / 1000000) - 20 * ((mp : ℝ) / (10000 + (mp : ℝ))) ∨ D = 0 := by
  by_cases hD0 : D = 0
  · exact Or.inr hD0
  · left
    have hD1 : 1 ≤ D := by omega
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
    have hupos : (0 : ℝ) < ((10000 + (mp : ℝ)) / 10000) ^ (20 : ℕ) := by positivity
    have hlog := Real.log_le_log (mul_pos hDpos hupos) hpow
    have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      have : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    rw [Real.log_mul hDpos.ne' hupos.ne', Real.log_pow, h64] at hlog
    have hnn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
    rw [abs_of_nonneg hnn]
    have hl2 := log2_hi
    have hlu := log_one_add_ge (p := mp)
    linarith

lemma log_le_of_gt64 {D mp : ℕ}
    (hpow : (D : ℝ) ≤ 64 * ((10000 + (mp : ℝ)) / 10000) ^ (20 : ℕ)) :
    |Real.log (D : ℝ)| ≤ 6 * (693148 / 1000000) + 20 * ((mp : ℝ) / 10000) ∨ D = 0 := by
  by_cases hD0 : D = 0
  · exact Or.inr hD0
  · left
    have hD1 : 1 ≤ D := by omega
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
    have hlog := Real.log_le_log hDpos hpow
    have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      have : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have hupos : (0 : ℝ) < ((10000 + (mp : ℝ)) / 10000) ^ (20 : ℕ) := by positivity
    rw [Real.log_mul (by norm_num) hupos.ne', Real.log_pow, h64] at hlog
    have hnn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
    rw [abs_of_nonneg hnn]
    have hl2 := log2_hi
    have hlu := log_one_add_le (p := mp)
    linarith

lemma D_le_of_interval {n a b q4 Dhi : ℕ}
    (hna : a ≤ n) (hnb : n ≤ b) (hq_pos : 0 < q4) (hq4 : q4 ^ 4 ≤ a) (hdiv : b / q4 < (Dhi + 1) ^ 2) :
    Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ Dhi := by
  have h1 : (q4 * q4) * (q4 * q4) ≤ n := by
    have : (q4 * q4) * (q4 * q4) = q4 ^ 4 := by ring
    omega
  have h2 : q4 * q4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr h1
  have h3 : q4 ≤ Nat.sqrt (Nat.sqrt n) := Nat.le_sqrt.mpr h2
  have hdiv1 : n / Nat.sqrt (Nat.sqrt n) ≤ n / q4 := Nat.div_le_div_left h3 hq_pos
  have hdiv2 : n / q4 ≤ b / q4 := Nat.div_le_div_right hnb
  have hlt : n / Nat.sqrt (Nat.sqrt n) < (Dhi + 1) ^ 2 :=
    (hdiv1.trans hdiv2).trans_lt hdiv
  have hsqrt_lt : Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < Dhi + 1 :=
    Nat.sqrt_lt'.mpr hlt
  omega

lemma cert_le64 {n a b q4 s p Dhi mp : ℕ}
    (hna : a ≤ n) (hnb : n ≤ b) (ha1 : 50000 < a) (hq_pos : 0 < q4) (hq4 : q4 ^ 4 ≤ a)
    (hdiv : b / q4 < (Dhi + 1) ^ 2)
    (hpow_a : (2 : ℝ) ^ s * ((10000 + (p : ℝ)) / 10000) ^ (20 : ℕ) ≤ (a : ℝ))
    (hpow_D : (Dhi : ℝ) * ((10000 + (mp : ℝ)) / 10000) ^ (20 : ℕ) ≤ 64 ∧
      0 ≤ 6 * (693148 / 1000000 : ℝ) - 20 * ((mp : ℝ) / (10000 + (mp : ℝ))) ∧
      (1 / 4 : ℝ) * pBound Dhi *
        (6 * (693148 / 1000000 : ℝ) - 20 * ((mp : ℝ) / (10000 + (mp : ℝ)))) ^ 2 + 9 / 20 ≤
      (1 / 20 : ℝ) * ((s : ℝ) * (693147 / 1000000) + 20 * ((p : ℝ) / (10000 + (p : ℝ)))) ^ 2) :
    (1 / 4 : ℝ) * pBound (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) *
      (Real.log (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) : ℝ)) ^ 2 + 9 / 20 ≤
    (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  set D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  have hD_le : D ≤ Dhi := D_le_of_interval hna hnb hq_pos hq4 hdiv
  have hp_mono : pBound D ≤ pBound Dhi := pBound_mono hD_le
  have hp_nn : 0 ≤ pBound D := pBound_pos D
  have hp_hi_nn : 0 ≤ pBound Dhi := pBound_pos Dhi
  have han_cast : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hna
  have hlog_n : (s : ℝ) * (693147 / 1000000) + 20 * ((p : ℝ) / (10000 + (p : ℝ))) ≤ Real.log (n : ℝ) :=
    log_ge_of_pow20 (by omega) (hpow_a.trans han_cast)
  have hLa_nn : 0 ≤ (s : ℝ) * (693147 / 1000000) + 20 * ((p : ℝ) / (10000 + (p : ℝ))) := by positivity
  have hsq_n :
      ((s : ℝ) * (693147 / 1000000) + 20 * ((p : ℝ) / (10000 + (p : ℝ)))) ^ 2 ≤
      (Real.log (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hLa_nn hlog_n 2
  have hD_cast : (D : ℝ) ≤ (Dhi : ℝ) := by exact_mod_cast hD_le
  have hupos : (0 : ℝ) ≤ ((10000 + (mp : ℝ)) / 10000) ^ (20 : ℕ) := by positivity
  have hpow_D' : (D : ℝ) * ((10000 + (mp : ℝ)) / 10000) ^ (20 : ℕ) ≤ 64 :=
    (mul_le_mul_of_nonneg_right hD_cast hupos).trans hpow_D.1
  rcases log_le_of_le64 hpow_D' with hlog_D | hD0
  · have hsq_D :
        (Real.log (D : ℝ)) ^ 2 ≤
        (6 * (693148 / 1000000 : ℝ) - 20 * ((mp : ℝ) / (10000 + (mp : ℝ)))) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hlog_D 2
    nlinarith [hpow_D.2.2, sq_nonneg (Real.log (D : ℝ))]
  · rw [hD0]
    simp only [Nat.cast_zero, Real.log_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add]
    have h0 : 0 ≤ (1 / 4 : ℝ) * pBound Dhi *
        (6 * (693148 / 1000000 : ℝ) - 20 * ((mp : ℝ) / (10000 + (mp : ℝ)))) ^ 2 := by positivity
    linarith [hpow_D.2.2]

lemma cert_gt64 {n a b q4 s p Dhi mp : ℕ}
    (hna : a ≤ n) (hnb : n ≤ b) (ha1 : 50000 < a) (hq_pos : 0 < q4) (hq4 : q4 ^ 4 ≤ a)
    (hdiv : b / q4 < (Dhi + 1) ^ 2)
    (hpow_a : (2 : ℝ) ^ s * ((10000 + (p : ℝ)) / 10000) ^ (20 : ℕ) ≤ (a : ℝ))
    (hpow_D : (Dhi : ℝ) ≤ 64 * ((10000 + (mp : ℝ)) / 10000) ^ (20 : ℕ) ∧
      (1 / 4 : ℝ) * pBound Dhi *
        (6 * (693148 / 1000000 : ℝ) + 20 * ((mp : ℝ) / 10000)) ^ 2 + 9 / 20 ≤
      (1 / 20 : ℝ) * ((s : ℝ) * (693147 / 1000000) + 20 * ((p : ℝ) / (10000 + (p : ℝ)))) ^ 2) :
    (1 / 4 : ℝ) * pBound (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) *
      (Real.log (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) : ℝ)) ^ 2 + 9 / 20 ≤
    (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  set D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  have hD_le : D ≤ Dhi := D_le_of_interval hna hnb hq_pos hq4 hdiv
  have hp_mono : pBound D ≤ pBound Dhi := pBound_mono hD_le
  have hp_nn : 0 ≤ pBound D := pBound_pos D
  have hp_hi_nn : 0 ≤ pBound Dhi := pBound_pos Dhi
  have han_cast : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hna
  have hlog_n : (s : ℝ) * (693147 / 1000000) + 20 * ((p : ℝ) / (10000 + (p : ℝ))) ≤ Real.log (n : ℝ) :=
    log_ge_of_pow20 (by omega) (hpow_a.trans han_cast)
  have hLa_nn : 0 ≤ (s : ℝ) * (693147 / 1000000) + 20 * ((p : ℝ) / (10000 + (p : ℝ))) := by positivity
  have hsq_n :
      ((s : ℝ) * (693147 / 1000000) + 20 * ((p : ℝ) / (10000 + (p : ℝ)))) ^ 2 ≤
      (Real.log (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hLa_nn hlog_n 2
  have hD_cast : (D : ℝ) ≤ (Dhi : ℝ) := by exact_mod_cast hD_le
  rcases log_le_of_gt64 (hD_cast.trans hpow_D.1) with hlog_D | hD0
  · have hsq_D :
        (Real.log (D : ℝ)) ^ 2 ≤
        (6 * (693148 / 1000000 : ℝ) + 20 * ((mp : ℝ) / 10000)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hlog_D 2
    nlinarith [hpow_D.2, sq_nonneg (Real.log (D : ℝ))]
  · rw [hD0]
    simp only [Nat.cast_zero, Real.log_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add]
    have h0 : 0 ≤ (1 / 4 : ℝ) * pBound Dhi *
        (6 * (693148 / 1000000 : ℝ) + 20 * ((mp : ℝ) / 10000)) ^ 2 := by positivity
    linarith [hpow_D.2]

lemma asymp_ge_160000 {n : ℕ} (hn : 160000 ≤ n) :
    (1 / 4 : ℝ) * pBound (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) *
      (Real.log (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) : ℝ)) ^ 2 + 9 / 20 ≤
    (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  set q4 := Nat.sqrt (Nat.sqrt n)
  set D := Nat.sqrt (n / q4)
  have h400 : 400 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hq20 : 20 ≤ q4 := Nat.le_sqrt.mpr (by omega)
  have hlt1 : Nat.sqrt n + 1 ≤ (q4 + 1) ^ 2 := by
    have h : Nat.sqrt n < (q4 + 1) * (q4 + 1) := Nat.lt_succ_sqrt (Nat.sqrt n)
    rw [sq]
    omega
  have hlt2 : n < (Nat.sqrt n + 1) ^ 2 := by
    have h : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    rw [sq]
    exact h
  have hn_lt_q4 : n < (q4 + 1) ^ 4 := by
    have hsq_le : (Nat.sqrt n + 1) ^ 2 ≤ ((q4 + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hlt1 2
    have hpow4 : ((q4 + 1) ^ 2) ^ 2 = (q4 + 1) ^ 4 := by ring
    omega
  have hD2_q4 : D ^ 2 * q4 ≤ n := by
    have h1 : D ^ 2 ≤ n / q4 := by
      rw [sq]
      exact Nat.sqrt_le (n / q4)
    exact (Nat.mul_le_mul_right q4 h1).trans (Nat.div_mul_le_self n q4)
  have hpow4_D : D ^ 8 * q4 ^ 4 ≤ n ^ 4 := by
    have h := Nat.pow_le_pow_left hD2_q4 4
    have hrw : (D ^ 2 * q4) ^ 4 = D ^ 8 * q4 ^ 4 := by ring
    rwa [hrw] at h
  have h20_21 : 20 * (q4 + 1) ≤ 21 * q4 := by omega
  have h20_21_4 : 20 ^ 4 * (q4 + 1) ^ 4 ≤ 21 ^ 4 * q4 ^ 4 := by
    have h := Nat.pow_le_pow_left h20_21 4
    have hr1 : (20 * (q4 + 1)) ^ 4 = 20 ^ 4 * (q4 + 1) ^ 4 := by ring
    have hr2 : (21 * q4) ^ 4 = 21 ^ 4 * q4 ^ 4 := by ring
    omega
  have hnat_main : 20 ^ 4 * D ^ 8 ≤ 21 ^ 4 * n ^ 3 := by
    have hq4_pos : 0 < q4 ^ 4 := Nat.pow_pos (by omega)
    refine Nat.le_of_mul_le_mul_right ?_ hq4_pos
    calc
      (20 ^ 4 * D ^ 8) * q4 ^ 4 = 20 ^ 4 * (D ^ 8 * q4 ^ 4) := by ring
      _ ≤ 20 ^ 4 * n ^ 4 := Nat.mul_le_mul_left _ hpow4_D
      _ = (20 ^ 4 * n) * n ^ 3 := by ring
      _ ≤ (20 ^ 4 * (q4 + 1) ^ 4) * n ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hn_lt_q4))
      _ ≤ (21 ^ 4 * q4 ^ 4) * n ^ 3 := Nat.mul_le_mul_right _ h20_21_4
      _ = (21 ^ 4 * n ^ 3) * q4 ^ 4 := by ring
  have hlog_n_ge : (119 / 10 : ℝ) ≤ Real.log (n : ℝ) := by
    have hpow : (2 : ℝ) ^ (17 : ℕ) * ((10000 + (100 : ℝ)) / 10000) ^ (20 : ℕ) ≤ (n : ℝ) := by
      have h160 : (160000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hc : (2 : ℝ) ^ (17 : ℕ) * ((10000 + (100 : ℝ)) / 10000) ^ (20 : ℕ) ≤ 160000 := by norm_num
      exact hc.trans h160
    have hl := log_ge_of_pow20 (n := n) (s := 17) (p := 100) (by omega) hpow
    linarith
  have hp_le : pBound D ≤ 131 / 100 := pBound_le_131 D
  have hp_nn : 0 ≤ pBound D := pBound_pos D
  by_cases hD0 : D = 0
  · rw [hD0]
    simp only [Nat.cast_zero, Real.log_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add]
    nlinarith
  · have hD1 : 1 ≤ D := by omega
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hreal_pow : (D : ℝ) ^ (8 : ℕ) ≤ (21 / 20 : ℝ) ^ (4 : ℕ) * (n : ℝ) ^ (3 : ℕ) := by
      have hc : (20 : ℝ) ^ (4 : ℕ) * (D : ℝ) ^ (8 : ℕ) ≤ (21 : ℝ) ^ (4 : ℕ) * (n : ℝ) ^ (3 : ℕ) := by
        exact_mod_cast hnat_main
      linarith
    have hlog8 := Real.log_le_log (pow_pos hD_pos 8) hreal_pow
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow] at hlog8
    have hl21 : Real.log (21 / 20 : ℝ) ≤ 1 / 20 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 21 / 20)
      linarith
    have hlogD_le : Real.log (D : ℝ) ≤ (3 / 8 : ℝ) * Real.log (n : ℝ) + 1 / 40 := by linarith
    have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
    have hsqD : (Real.log (D : ℝ)) ^ 2 ≤ ((3 / 8 : ℝ) * Real.log (n : ℝ) + 1 / 40) ^ 2 :=
      pow_le_pow_left₀ hlogD_nn hlogD_le 2
    nlinarith [sq_nonneg (Real.log (D : ℝ)), sq_nonneg (Real.log (n : ℝ) - 119 / 10)]

end AuxTotientFinalClosure

open AuxTotientFinalClosure in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn
  change (1 / 4 : ℝ) * pBound (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) *
    (Real.log (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) : ℝ)) ^ 2 + 9 / 20 ≤
    (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2
  by_cases hn_50399 : n ≤ 50399
  · exact cert_le64 (a := 50001) (b := 50399) (q4 := 14) (s := 15) (p := 213) (Dhi := 59) (mp := 40) (by omega) hn_50399 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_50624 : n ≤ 50624
  · exact cert_le64 (a := 50400) (b := 50624) (q4 := 14) (s := 15) (p := 217) (Dhi := 60) (mp := 32) (by omega) hn_50624 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_55814 : n ≤ 55814
  · exact cert_le64 (a := 50625) (b := 55814) (q4 := 15) (s := 15) (p := 219) (Dhi := 60) (mp := 32) (by omega) hn_55814 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_59534 : n ≤ 59534
  · exact cert_le64 (a := 55815) (b := 59534) (q4 := 15) (s := 15) (p := 269) (Dhi := 62) (mp := 15) (by omega) hn_59534 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_63374 : n ≤ 63374
  · exact cert_le64 (a := 59535) (b := 63374) (q4 := 15) (s := 15) (p := 303) (Dhi := 64) (mp := 0) (by omega) hn_63374 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_65339 : n ≤ 65339
  · exact cert_gt64 (a := 63375) (b := 65339) (q4 := 15) (s := 15) (p := 335) (Dhi := 65) (mp := 8) (by omega) hn_65339 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_65535 : n ≤ 65535
  · exact cert_gt64 (a := 65340) (b := 65535) (q4 := 15) (s := 15) (p := 351) (Dhi := 66) (mp := 16) (by omega) hn_65535 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_71823 : n ≤ 71823
  · exact cert_gt64 (a := 65536) (b := 71823) (q4 := 16) (s := 16) (p := 0) (Dhi := 66) (mp := 16) (by omega) hn_71823 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_78399 : n ≤ 78399
  · exact cert_gt64 (a := 71824) (b := 78399) (q4 := 16) (s := 16) (p := 45) (Dhi := 69) (mp := 38) (by omega) hn_78399 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_82943 : n ≤ 82943
  · exact cert_gt64 (a := 78400) (b := 82943) (q4 := 16) (s := 16) (p := 90) (Dhi := 71) (mp := 53) (by omega) hn_82943 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_83520 : n ≤ 83520
  · exact cert_gt64 (a := 82944) (b := 83520) (q4 := 16) (s := 16) (p := 118) (Dhi := 72) (mp := 60) (by omega) hn_83520 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_93091 : n ≤ 93091
  · exact cert_gt64 (a := 83521) (b := 93091) (q4 := 17) (s := 16) (p := 121) (Dhi := 73) (mp := 67) (by omega) hn_93091 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_100792 : n ≤ 100792
  · exact cert_gt64 (a := 93092) (b := 100792) (q4 := 17) (s := 16) (p := 177) (Dhi := 76) (mp := 87) (by omega) hn_100792 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_104975 : n ≤ 104975
  · exact cert_gt64 (a := 100793) (b := 104975) (q4 := 17) (s := 16) (p := 217) (Dhi := 78) (mp := 100) (by omega) hn_104975 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_118097 : n ≤ 118097
  · exact cert_gt64 (a := 104976) (b := 118097) (q4 := 18) (s := 16) (p := 238) (Dhi := 80) (mp := 113) (by omega) hn_118097 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_130049 : n ≤ 130049
  · exact cert_gt64 (a := 118098) (b := 130049) (q4 := 18) (s := 16) (p := 298) (Dhi := 84) (mp := 137) (by omega) hn_130049 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_130320 : n ≤ 130320
  · exact cert_gt64 (a := 130050) (b := 130320) (q4 := 18) (s := 16) (p := 348) (Dhi := 85) (mp := 143) (by omega) hn_130320 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_147135 : n ≤ 147135
  · exact cert_gt64 (a := 130321) (b := 147135) (q4 := 19) (s := 16) (p := 349) (Dhi := 87) (mp := 155) (by omega) hn_147135 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  by_cases hn_159999 : n ≤ 159999
  · exact cert_gt64 (a := 147136) (b := 159999) (q4 := 19) (s := 17) (p := 57) (Dhi := 91) (mp := 178) (by omega) hn_159999 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num [pBound])
  exact asymp_ge_160000 (by omega)
