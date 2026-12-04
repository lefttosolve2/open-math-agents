import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R2
import Mathlib

open Real

lemma c_ge_two (B : ℕ) : 2 * B ≤ (B + 4) ^ 2 := by
  suffices 2 * (B : ℝ) ≤ ((B + 4) ^ 2 : ℝ) by exact_mod_cast this
  have hc : ((B + 4) ^ 2 : ℝ) = ((B : ℝ) + 4) ^ 2 := by norm_cast
  rw [hc]
  nlinarith [sq_nonneg (B : ℝ)]

lemma log_two_gt_half : (1 / 2 : ℝ) < log 2 := by
  have hnum : (1 / 2 : ℝ) < 0.6931471803 := by norm_num
  exact hnum.trans log_two_gt_d9

lemma log_two_le_one : log 2 ≤ (1 : ℝ) := by
  have hlt : log 2 < 0.6931471808 := log_two_lt_d9
  have hnum : (0.6931471808 : ℝ) < 1 := by norm_num
  exact hlt.le.trans hnum.le

lemma one_add_log_two_gt : (3 / 2 : ℝ) < 1 + log 2 := by
  linarith [log_two_gt_half]

lemma pow_ratio_le_nine (n : ℕ) (hn : 1 ≤ n) :
    ((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ (2 * n) ≤ (9 : ℝ) := by
  set den : ℝ := 2 * (n : ℝ) + 5
  set x : ℝ := (2 * (n : ℝ) + 7) / den
  set t : ℝ := den / 2
  have hden : 0 < den := by positivity
  have ht : 0 < t := by positivity
  have hxpos : 0 < x := by positivity
  have hx1 : 1 ≤ x := by
    rw [le_div_iff₀ hden]
    linarith
  have hxeq : x = 1 + t⁻¹ := by
    have hden2 : den + 2 = 2 * (n : ℝ) + 7 := by
      unfold den
      ring
    calc
      x = (2 * (n : ℝ) + 7) / den := rfl
      _ = (den + 2) / den := by rw [hden2]
      _ = 1 + 2 / den := by rw [add_div, div_self hden.ne']
      _ = 1 + t⁻¹ := by
        have htinv : t⁻¹ = 2 / den := by
          unfold t
          field_simp
        rw [htinv]
  have hle : 1 + t⁻¹ ≤ exp (t⁻¹) := by
    simpa [add_comm] using add_one_le_exp (t⁻¹)
  have hpow : x ^ t ≤ exp 1 := by
    rw [hxeq]
    have hcmp : (1 + t⁻¹) ^ t ≤ (exp (t⁻¹)) ^ t :=
      rpow_le_rpow (by positivity) hle ht.le
    have hexp : (exp (t⁻¹)) ^ t = exp 1 := by
      rw [← exp_mul, inv_mul_cancel₀ ht.ne']
    exact hcmp.trans_eq hexp
  have hsq : x ^ (2 * t) ≤ (exp 1) ^ 2 := by
    have hxnn : 0 ≤ x := hxpos.le
    calc
      x ^ (2 * t) = x ^ (t * 2) := by rw [mul_comm]
      _ = (x ^ t) ^ (2 : ℝ) := by rw [rpow_mul hxnn]
      _ = (x ^ t) ^ 2 := by rw [rpow_two]
      _ ≤ (exp 1) ^ 2 := by
        exact pow_le_pow_left₀ (rpow_nonneg hxnn t) hpow 2
  have hnine : (exp 1) ^ 2 < 9 := by
    have hlt : (exp 1) ^ 2 < (3 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ exp_one_lt_three (exp_pos 1).le (by decide : (2 : ℕ) ≠ 0)
    have hsq3 : (3 : ℝ) ^ 2 = 9 := by norm_num
    linarith
  have hexpLe : ((2 * n : ℕ) : ℝ) ≤ 2 * t := by
    push_cast
    unfold t den
    linarith
  have hnp : x ^ (2 * n) ≤ x ^ (2 * t) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hx1 hexpLe
  exact hnp.trans (hsq.trans_lt hnine).le

lemma absorb_step (n : ℕ) :
    (2 * (n : ℝ) + 9) ^ 2 ≤ (9 / 4) * (2 * (n : ℝ) + 7) ^ 2 := by
  have hlin : 2 * (n : ℝ) + 9 ≤ (3 / 2) * (2 * (n : ℝ) + 7) := by linarith
  have hnn : 0 ≤ 2 * (n : ℝ) + 9 := by positivity
  calc
    (2 * (n : ℝ) + 9) ^ 2 ≤ ((3 / 2) * (2 * (n : ℝ) + 7)) ^ 2 :=
      pow_le_pow_left₀ hnn hlin 2
    _ = (9 / 4) * (2 * (n : ℝ) + 7) ^ 2 := by ring

set_option maxHeartbeats 8000000 in
lemma absorb_pow (n : ℕ) (hn : 8 ≤ n) :
    (36 : ℝ) * (2 * (n : ℝ) + 7) ^ 2 ≤ (3 / 2) ^ (2 * n + 9) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hnext : (36 : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 7) ^ 2
        ≤ (9 / 4) * (3 / 2) ^ (2 * n + 9) := by
      have hrewrite : 2 * ((n + 1 : ℕ) : ℝ) + 7 = 2 * (n : ℝ) + 9 := by
        push_cast
        ring
      rw [hrewrite]
      calc
        (36 : ℝ) * (2 * (n : ℝ) + 9) ^ 2
            ≤ (36 : ℝ) * ((9 / 4) * (2 * (n : ℝ) + 7) ^ 2) :=
          mul_le_mul_of_nonneg_left (absorb_step n) (by norm_num)
        _ = (9 / 4) * ((36 : ℝ) * (2 * (n : ℝ) + 7) ^ 2) := by ring
        _ ≤ (9 / 4) * (3 / 2) ^ (2 * n + 9) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
    have hrhs : (3 / 2 : ℝ) ^ (2 * (n + 1) + 9)
        = (9 / 4) * (3 / 2) ^ (2 * n + 9) := by
      have hidx : 2 * (n + 1) + 9 = 2 * n + 9 + 2 := by omega
      rw [hidx, pow_add]
      have hsq : (3 / 2 : ℝ) ^ 2 = 9 / 4 := by norm_num
      rw [hsq]
      ring
    exact hnext.trans_eq hrhs.symm

lemma a_succ_mul (n : ℕ) :
    (((n + 1 : ℕ) : ℝ) + 4) ^ 2 * (3 / 2) ^ (((n + 1) + 4) ^ 2)
      = (((n + 5 : ℝ) / (n + 4 : ℝ)) ^ 2 * (3 / 2) ^ (2 * n + 9))
        * (((n + 4) ^ 2 : ℝ) * (3 / 2) ^ ((n + 4) ^ 2)) := by
  have h5 : (n + 1) + 4 = n + 5 := by omega
  have hsum : (n + 5) ^ 2 = (n + 4) ^ 2 + (2 * n + 9) := by ring
  have hpow : (3 / 2 : ℝ) ^ (((n + 1) + 4) ^ 2)
      = (3 / 2) ^ ((n + 4) ^ 2) * (3 / 2) ^ (2 * n + 9) := by
    rw [h5, hsum, pow_add]
  have hA : (((n + 1 : ℕ) : ℝ) + 4) ^ 2
      = ((n + 5 : ℝ) / (n + 4 : ℝ)) ^ 2 * (((n + 4) ^ 2 : ℝ)) := by
    have hL : ((n + 1 : ℕ) : ℝ) + 4 = ((n + 5 : ℕ) : ℝ) := by norm_cast
    have hR : (((n + 4) ^ 2 : ℝ)) = ((n + 4 : ℕ) : ℝ) ^ 2 := by norm_cast
    rw [hL, hR]
    have h4 : ((n + 4 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h4]
    norm_cast
  calc
    (((n + 1 : ℕ) : ℝ) + 4) ^ 2 * (3 / 2) ^ (((n + 1) + 4) ^ 2)
        = (((n + 1 : ℕ) : ℝ) + 4) ^ 2
            * ((3 / 2) ^ ((n + 4) ^ 2) * (3 / 2) ^ (2 * n + 9)) := by rw [hpow]
    _ = (((n + 5 : ℝ) / (n + 4 : ℝ)) ^ 2 * (((n + 4) ^ 2 : ℝ)))
          * ((3 / 2) ^ ((n + 4) ^ 2) * (3 / 2) ^ (2 * n + 9)) := by rw [hA]
    _ = (((n + 5 : ℝ) / (n + 4 : ℝ)) ^ 2 * (3 / 2) ^ (2 * n + 9))
          * (((n + 4) ^ 2 : ℝ) * (3 / 2) ^ ((n + 4) ^ 2)) := by ac_rfl

lemma b_succ_mul (n : ℕ) (hn : 1 ≤ n) :
    (((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 5) ^ (n + 1)) ^ 2
      = ((((n + 1 : ℝ) / (n : ℝ)) ^ 2) * ((2 * (n : ℝ) + 7) ^ 2)
          * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ (2 * n)))
        * (((n : ℝ) * (2 * (n : ℝ) + 5) ^ n) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd : (2 * (n : ℝ) + 5) ≠ 0 := by positivity
  have h7 : 2 * ((n + 1 : ℕ) : ℝ) + 5 = 2 * (n : ℝ) + 7 := by
    push_cast
    ring
  rw [h7]
  have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_cast
  rw [hc]
  have hdiv : (2 * (n : ℝ) + 7) ^ n
      = ((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ n * (2 * (n : ℝ) + 5) ^ n := by
    rw [div_pow, div_mul_cancel₀ ((2 * (n : ℝ) + 7) ^ n) (pow_ne_zero n hd)]
  have hcancel : (2 * (n : ℝ) + 7) ^ (n + 1)
      = (2 * (n : ℝ) + 7) * ((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ n
        * (2 * (n : ℝ) + 5) ^ n := by
    rw [pow_succ, mul_comm, hdiv]
    ac_rfl
  calc
    (((n : ℝ) + 1) * (2 * (n : ℝ) + 7) ^ (n + 1)) ^ 2
        = (((n : ℝ) + 1) * ((2 * (n : ℝ) + 7)
            * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ n)
            * (2 * (n : ℝ) + 5) ^ n)) ^ 2 := by rw [hcancel]
    _ = ((((n : ℝ) + 1) / (n : ℝ) * (n : ℝ))
          * ((2 * (n : ℝ) + 7)
            * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ n)
            * (2 * (n : ℝ) + 5) ^ n)) ^ 2 := by
          conv_lhs => rw [← div_mul_cancel₀ ((n : ℝ) + 1) hn0]
    _ = (((((n : ℝ) + 1) / (n : ℝ)) * (2 * (n : ℝ) + 7)
            * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ n))
          * ((n : ℝ) * (2 * (n : ℝ) + 5) ^ n)) ^ 2 := by ac_rfl
    _ = ((((n : ℝ) + 1) / (n : ℝ)) * (2 * (n : ℝ) + 7)
            * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ n)) ^ 2
          * (((n : ℝ) * (2 * (n : ℝ) + 5) ^ n) ^ 2) := by rw [mul_pow]
    _ = (((n : ℝ) + 1) / (n : ℝ)) ^ 2 * (2 * (n : ℝ) + 7) ^ 2
          * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ n) ^ 2
          * (((n : ℝ) * (2 * (n : ℝ) + 5) ^ n) ^ 2) := by
          rw [mul_pow, mul_pow]
    _ = (((n : ℝ) + 1) / (n : ℝ)) ^ 2 * (2 * (n : ℝ) + 7) ^ 2
          * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ (2 * n))
          * (((n : ℝ) * (2 * (n : ℝ) + 5) ^ n) ^ 2) := by
          rw [← pow_mul, mul_comm n 2]

lemma b_factor_le (n : ℕ) (hn : 1 ≤ n) :
    (((n + 1 : ℝ) / (n : ℝ)) ^ 2) * (2 * (n : ℝ) + 7) ^ 2
        * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ (2 * n))
      ≤ (36 : ℝ) * (2 * (n : ℝ) + 7) ^ 2 := by
  have hlin : (n + 1 : ℝ) / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast (by omega : (0 : ℕ) < n))]
    exact_mod_cast (by omega : n + 1 ≤ 2 * n)
  have hsq : ((n + 1 : ℝ) / (n : ℝ)) ^ 2 ≤ 4 := by
    have hnn : 0 ≤ (n + 1 : ℝ) / (n : ℝ) := by positivity
    have hpow := pow_le_pow_left₀ hnn hlin 2
    have hfour : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [hfour] at hpow
    exact hpow
  have h9 := pow_ratio_le_nine n hn
  have hprod :
      ((n + 1 : ℝ) / (n : ℝ)) ^ 2
        * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ (2 * n)) ≤ 4 * 9 := by
    have h9nn : 0 ≤ (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ (2 * n)) := by positivity
    calc
      ((n + 1 : ℝ) / (n : ℝ)) ^ 2
          * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ (2 * n))
          ≤ 4 * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ (2 * n)) :=
        mul_le_mul_of_nonneg_right hsq h9nn
      _ ≤ 4 * 9 := mul_le_mul_of_nonneg_left h9 (by norm_num)
  have hpos : 0 ≤ (2 * (n : ℝ) + 7) ^ 2 := by positivity
  calc
    (((n + 1 : ℝ) / (n : ℝ)) ^ 2) * (2 * (n : ℝ) + 7) ^ 2
        * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ (2 * n))
        = ((((n + 1 : ℝ) / (n : ℝ)) ^ 2)
            * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ (2 * n)))
          * (2 * (n : ℝ) + 7) ^ 2 := by ring
    _ ≤ (4 * 9) * (2 * (n : ℝ) + 7) ^ 2 := mul_le_mul_of_nonneg_right hprod hpos
    _ = (36 : ℝ) * (2 * (n : ℝ) + 7) ^ 2 := by ring

lemma a_factor_ge (n : ℕ) :
    (3 / 2 : ℝ) ^ (2 * n + 9)
      ≤ ((n + 5 : ℝ) / (n + 4 : ℝ)) ^ 2 * (3 / 2) ^ (2 * n + 9) := by
  have h1 : (1 : ℝ) ≤ (n + 5 : ℝ) / (n + 4 : ℝ) := by
    rw [one_le_div (by positivity)]
    linarith
  have hpow : (1 : ℝ) ≤ ((n + 5 : ℝ) / (n + 4 : ℝ)) ^ 2 := one_le_pow₀ h1
  calc
    (3 / 2) ^ (2 * n + 9) = 1 * (3 / 2) ^ (2 * n + 9) := by ring
    _ ≤ ((n + 5 : ℝ) / (n + 4 : ℝ)) ^ 2 * (3 / 2) ^ (2 * n + 9) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)

set_option maxHeartbeats 80000000 in
lemma absorb_num (B : ℕ) (hB : 1 ≤ B) :
    ((B : ℝ) * (2 * (B : ℝ) + 5) ^ B) ^ 2
      ≤ ((B + 4) ^ 2 : ℝ) * (3 / 2) ^ ((B + 4) ^ 2) := by
  rcases lt_or_ge B 8 with hlt | hge
  · interval_cases B <;> norm_num
  · clear hB
    induction B, hge using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hn1 : 1 ≤ n := by omega
      rw [b_succ_mul n hn1, a_succ_mul n]
      have hbf := b_factor_le n hn1
      have hap := absorb_pow n hn
      have haf := a_factor_ge n
      have hfac :
          (((n + 1 : ℝ) / (n : ℝ)) ^ 2) * (2 * (n : ℝ) + 7) ^ 2
              * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ (2 * n))
            ≤ ((n + 5 : ℝ) / (n + 4 : ℝ)) ^ 2 * (3 / 2) ^ (2 * n + 9) := by
        calc
          (((n + 1 : ℝ) / (n : ℝ)) ^ 2) * (2 * (n : ℝ) + 7) ^ 2
              * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ (2 * n))
              ≤ (36 : ℝ) * (2 * (n : ℝ) + 7) ^ 2 := hbf
          _ ≤ (3 / 2) ^ (2 * n + 9) := hap
          _ ≤ ((n + 5 : ℝ) / (n + 4 : ℝ)) ^ 2 * (3 / 2) ^ (2 * n + 9) := haf
      calc
        ((((n + 1 : ℝ) / (n : ℝ)) ^ 2) * ((2 * (n : ℝ) + 7) ^ 2)
            * (((2 * (n : ℝ) + 7) / (2 * (n : ℝ) + 5)) ^ (2 * n)))
            * (((n : ℝ) * (2 * (n : ℝ) + 5) ^ n) ^ 2)
            ≤ (((n + 5 : ℝ) / (n + 4 : ℝ)) ^ 2 * (3 / 2) ^ (2 * n + 9))
              * (((n : ℝ) * (2 * (n : ℝ) + 5) ^ n) ^ 2) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
        _ ≤ (((n + 5 : ℝ) / (n + 4 : ℝ)) ^ 2 * (3 / 2) ^ (2 * n + 9))
              * (((n + 4) ^ 2 : ℝ) * (3 / 2) ^ ((n + 4) ^ 2)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)

set_option maxHeartbeats 8000000 in
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R2.H3 := by
  intro B
  refine ⟨(B + 4) ^ 2, ?_⟩
  intro N q m hN hm hlog
  set C : ℕ := (B + 4) ^ 2
  set L : ℝ := log (N : ℝ)
  set Q : ℝ := 1 + log ((q + 1 : ℕ) : ℝ)
  have hlog' : (C : ℝ) * Q ^ C ≤ L := by
    simpa [C, L, Q] using hlog
  have hL0 : 0 ≤ L := log_nonneg (by exact_mod_cast hN)
  by_cases hB0 : B = 0
  · subst hB0
    simpa [L, pow_zero, zero_mul] using hL0
  · have hB : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr hB0
    have hQ1 : (1 : ℝ) ≤ Q := by
      have h1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ q + 1 by omega)
      have hlogq0 : 0 ≤ log ((q + 1 : ℕ) : ℝ) := log_nonneg h1
      change 1 ≤ 1 + log ((q + 1 : ℕ) : ℝ)
      linarith
    have hQC1 : (1 : ℝ) ≤ Q ^ C := one_le_pow₀ hQ1
    have hLgeC : (C : ℝ) ≤ L := by
      calc
        (C : ℝ) = (C : ℝ) * 1 := by ring
        _ ≤ (C : ℝ) * Q ^ C := mul_le_mul_of_nonneg_left hQC1 (Nat.cast_nonneg C)
        _ ≤ L := hlog'
    by_cases hm0 : m = 0
    · subst hm0
      have hBC : (B : ℝ) ≤ (C : ℝ) := by
        have hc : (C : ℝ) = ((B : ℝ) + 4) ^ 2 := by
          simp [C]
        rw [hc]
        nlinarith [sq_nonneg (B : ℝ)]
      have hBL : (B : ℝ) ≤ L := hBC.trans hLgeC
      simpa [L, log_one, one_pow, mul_one] using hBL
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hq : 1 ≤ q := by
        by_contra hq0
        have hqz : q = 0 := by omega
        subst hqz
        have hmle : (m : ℝ) ≤ 0 := by simpa [L] using hm
        have hmzero : (m : ℝ) = 0 := le_antisymm hmle (Nat.cast_nonneg m)
        exact hm0 (by exact_mod_cast hmzero)
      have hQgt : (3 / 2 : ℝ) < Q := by
        have hq2 : (2 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ q + 1)
        have hmono : log 2 ≤ log ((q + 1 : ℕ) : ℝ) := log_le_log (by norm_num) hq2
        have hbase := one_add_log_two_gt
        change (3 / 2 : ℝ) < 1 + log ((q + 1 : ℕ) : ℝ)
        linarith
      have hthree : (3 / 2 : ℝ) ≤ Q := hQgt.le
      have hpow3 : (3 / 2) ^ C ≤ Q ^ C := pow_le_pow_left₀ (by norm_num) hthree C
      have hLbig : (C : ℝ) * (3 / 2) ^ C ≤ L := by
        calc
          (C : ℝ) * (3 / 2) ^ C ≤ (C : ℝ) * Q ^ C :=
            mul_le_mul_of_nonneg_left hpow3 (Nat.cast_nonneg C)
          _ ≤ L := hlog'
      have hL1 : (1 : ℝ) ≤ L := by
        have hC1 : (1 : ℝ) ≤ (C : ℝ) := by
          exact_mod_cast Nat.one_le_pow 2 (B + 4) (by omega : 0 < B + 4)
        exact hC1.trans hLgeC
      have hm2 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
        have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      have hlogm1 : log ((m : ℝ) + 1) ≤ log 2 + log (m : ℝ) := by
        have hmpos : 0 < (m : ℝ) + 1 := by positivity
        have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        calc
          log ((m : ℝ) + 1) ≤ log (2 * (m : ℝ)) := log_le_log hmpos hm2
          _ = log 2 + log (m : ℝ) := log_mul (by norm_num) hmne
      have hmR : (m : ℝ) ≤ (4 : ℝ) * (q : ℝ) * (1 + L) := by
        have := hm
        simp only [L] at this
        exact this
      have hrhs : 0 < (4 : ℝ) * (q : ℝ) * (1 + L) := by
        have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
        have h1L : 0 < 1 + L := by linarith
        positivity
      have hlogm : log (m : ℝ) ≤ log ((4 : ℝ) * (q : ℝ) * (1 + L)) := by
        exact log_le_log (by exact_mod_cast (by omega : 0 < m)) hmR
      have hsplit : log ((4 : ℝ) * (q : ℝ) * (1 + L))
          = 2 * log 2 + log (q : ℝ) + log (1 + L) := by
        have h4 : (4 : ℝ) ≠ 0 := by norm_num
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have h1L : 1 + L ≠ 0 := by linarith [hL0]
        have h4q : (4 : ℝ) * (q : ℝ) ≠ 0 := mul_ne_zero h4 hq0
        have hlog4 : log (4 : ℝ) = 2 * log 2 := by
          have : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, log_pow]
          norm_num
        rw [log_mul h4q h1L, log_mul h4 hq0, hlog4]
      have hlogq : log (q : ℝ) ≤ Q - 1 := by
        have hqpos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        have hqle : (q : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : q ≤ q + 1)
        have hmono : log (q : ℝ) ≤ log ((q + 1 : ℕ) : ℝ) := log_le_log hqpos hqle
        have hQdef : Q = 1 + log ((q + 1 : ℕ) : ℝ) := rfl
        linarith
      have h2L : 1 + L ≤ 2 * L := by linarith
      have hlog1L : log (1 + L) ≤ log 2 + log L := by
        have hpos : 0 < 1 + L := by linarith
        have hLpos : 0 < L := by linarith
        calc
          log (1 + L) ≤ log (2 * L) := log_le_log hpos h2L
          _ = log 2 + log L := log_mul (by norm_num) hLpos.ne'
      have hsum : 1 + log ((m : ℝ) + 1) ≤ Q + 4 * log 2 + log L := by
        linarith [hlogm1, hlogm, hsplit, hlogq, hlog1L]
      have hsum' : 1 + log ((m : ℝ) + 1) ≤ Q + 4 + log L := by
        linarith [hsum, log_two_le_one]
      set ε : ℝ := 1 / (2 * (B : ℝ))
      have hε : 0 < ε := by positivity
      have hLpos : 0 < L := by linarith
      have hlogL : log L ≤ (2 * (B : ℝ)) * L ^ ε := by
        have hdiv := log_le_rpow_div hLpos.le hε
        have hinv : ε⁻¹ = 2 * (B : ℝ) := by
          unfold ε
          field_simp
        calc
          log L ≤ L ^ ε / ε := hdiv
          _ = (2 * (B : ℝ)) * L ^ ε := by rw [div_eq_mul_inv, hinv, mul_comm]
      have hC2 : 2 * B ≤ C := by simpa [C] using c_ge_two B
      have hQpow : Q ^ (2 * B) ≤ Q ^ C := pow_le_pow_right₀ hQ1 hC2
      have hQleC : Q ^ C ≤ (C : ℝ) * Q ^ C := by
        have hC1 : (1 : ℝ) ≤ (C : ℝ) := by
          exact_mod_cast Nat.one_le_pow 2 (B + 4) (by omega : 0 < B + 4)
        calc
          Q ^ C = 1 * Q ^ C := by ring
          _ ≤ (C : ℝ) * Q ^ C := mul_le_mul_of_nonneg_right hC1 (by positivity)
      have hLQ : Q ^ (2 * B) ≤ L := by
        calc
          Q ^ (2 * B) ≤ Q ^ C := hQpow
          _ ≤ (C : ℝ) * Q ^ C := hQleC
          _ ≤ L := hlog'
      have hQeps : Q ≤ L ^ ε := by
        have h2B : 0 < 2 * (B : ℝ) := by positivity
        have hQnn : 0 ≤ Q := by linarith
        rw [← rpow_le_rpow_iff hQnn (rpow_nonneg hLpos.le ε) h2B]
        rw [← rpow_mul hLpos.le]
        have hmul : ε * (2 * (B : ℝ)) = 1 := by
          unfold ε
          field_simp
        rw [hmul, rpow_one]
        have hexp : Q ^ (2 * (B : ℝ)) = Q ^ (2 * B) := by
          have hcoe : (2 * (B : ℝ)) = ((2 * B : ℕ) : ℝ) := by
            push_cast
            ring
          rw [hcoe, rpow_natCast]
        rw [hexp]
        exact hLQ
      have hfour : (4 : ℝ) ≤ 4 * L ^ ε := by
        have hone : (1 : ℝ) ≤ L ^ ε := one_le_rpow hL1 hε.le
        calc
          (4 : ℝ) = 4 * 1 := by ring
          _ ≤ 4 * L ^ ε := mul_le_mul_of_nonneg_left hone (by norm_num)
      have hbound : Q + 4 + log L ≤ (2 * (B : ℝ) + 5) * L ^ ε := by
        calc
          Q + 4 + log L ≤ L ^ ε + 4 * L ^ ε + (2 * (B : ℝ)) * L ^ ε := by
            linarith [hQeps, hfour, hlogL]
          _ = (2 * (B : ℝ) + 5) * L ^ ε := by ring
      have hbase0 : 0 ≤ Q + 4 + log L := by
        have hlogLn : 0 ≤ log L := log_nonneg hL1
        linarith
      have hpowB : (Q + 4 + log L) ^ B ≤ ((2 * (B : ℝ) + 5) * L ^ ε) ^ B :=
        pow_le_pow_left₀ hbase0 hbound B
      have hsqrt : (L ^ ε) ^ B = √L := by
        rw [← rpow_natCast, ← rpow_mul hLpos.le]
        have hhalf : ε * (B : ℝ) = 1 / 2 := by
          unfold ε
          field_simp
        rw [hhalf, ← sqrt_eq_rpow]
      have hsq : ((B : ℝ) * (2 * (B : ℝ) + 5) ^ B) ^ 2 ≤ L := by
        calc
          ((B : ℝ) * (2 * (B : ℝ) + 5) ^ B) ^ 2
              ≤ ((B + 4) ^ 2 : ℝ) * (3 / 2) ^ ((B + 4) ^ 2) := absorb_num B hB
          _ = (C : ℝ) * (3 / 2) ^ C := by simp [C]
          _ ≤ L := hLbig
      have hcoeff : (B : ℝ) * (2 * (B : ℝ) + 5) ^ B ≤ √L := by
        rw [Real.le_sqrt (by positivity) hLpos.le]
        exact hsq
      have hmid : (B : ℝ) * (2 * (B : ℝ) + 5) ^ B * √L ≤ L := by
        calc
          (B : ℝ) * (2 * (B : ℝ) + 5) ^ B * √L ≤ √L * √L :=
            mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg L)
          _ = L := Real.mul_self_sqrt hLpos.le
      have hbase1 : 0 ≤ 1 + log ((m : ℝ) + 1) := by
        have hmge : (1 : ℝ) ≤ (m : ℝ) + 1 := by
          have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          linarith
        have : 0 ≤ log ((m : ℝ) + 1) := log_nonneg hmge
        linarith
      calc
        (B : ℝ) * (1 + log ((m : ℝ) + 1)) ^ B
            ≤ (B : ℝ) * (Q + 4 + log L) ^ B :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase1 hsum' B) (Nat.cast_nonneg B)
        _ ≤ (B : ℝ) * ((2 * (B : ℝ) + 5) * L ^ ε) ^ B :=
          mul_le_mul_of_nonneg_left hpowB (Nat.cast_nonneg B)
        _ = (B : ℝ) * ((2 * (B : ℝ) + 5) ^ B * (L ^ ε) ^ B) := by rw [mul_pow]
        _ = (B : ℝ) * ((2 * (B : ℝ) + 5) ^ B * √L) := by rw [hsqrt]
        _ = (B : ℝ) * (2 * (B : ℝ) + 5) ^ B * √L := by ring
        _ ≤ L := hmid
        _ = log (N : ℝ) := by simp [L]
