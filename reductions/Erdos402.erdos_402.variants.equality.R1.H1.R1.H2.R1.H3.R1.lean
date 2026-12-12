import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1

-- Reduction Erdos402.erdos_402.variants.equality.R1.H1.R1.H2.R1.H3.R1 of step Erdos402.erdos_402.variants.equality.R1.H1.R1.H2.R1.H3
-- Credit: @YULAM24

/-! Each hypothesis is an integer prime-gap bound on part of the range.
The rational upper bounds for the logarithm are checked in the proof,
so each hypothesis is suitable for a finite prime certificate. -/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H3_R1

private theorem exp_bound_nat (k : ℕ) :
    (2.7182818283 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  calc
    (2.7182818283 : ℝ) ^ k ≤ Real.exp 1 ^ k :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
    _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

private theorem log_bound_nat {b : ℝ} (hb : 0 < b) (k : ℕ)
    (h : b ≤ (2.7182818283 : ℝ) ^ k) : Real.log b ≤ (k : ℝ) :=
  (Real.log_le_iff_le_exp hb).2 (h.trans (exp_bound_nat k))

-- uses note #939390
private theorem first_log_bound : Real.log (468991867 : ℝ) ≤ 1997 / 100 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).2
  have hexp : Real.exp (1997 / 100) * Real.exp (3 / 100) = Real.exp 20 := by
    rw [← Real.exp_add]
    norm_num
  have hfraction : Real.exp (3 / 100 : ℝ) ≤ 100 / 97 := by
    simpa only [show (1 : ℝ) / (1 - 3 / 100) = 100 / 97 by norm_num] using
      Real.exp_bound_div_one_sub_of_interval (x := (3 / 100 : ℝ)) (by norm_num) (by norm_num)
  have hproduct : Real.exp 20 ≤ Real.exp (1997 / 100) * (100 / 97) := by
    rw [← hexp]
    exact mul_le_mul_of_nonneg_left hfraction (Real.exp_pos _).le
  have hnum : (468991867 : ℝ) * (100 / 97) ≤ (2.7182818283 : ℝ) ^ 20 := by
    norm_num
  exact le_of_mul_le_mul_right (hnum.trans ((exp_bound_nat 20).trans hproduct))
    (by norm_num)

private theorem interval_of_integer_bound {lo hi k d : ℕ}
    (hlo : 1 ≤ lo) (hd : 0 < d) (hlog : Real.log (hi : ℝ) ≤ (k : ℝ) / d)
    (hprime : ∀ n : ℕ, lo ≤ n → n < hi → ∃ r : ℕ,
      r.Prime ∧ n < r ∧ 5000 * k ^ 2 * (r - n) ≤ d ^ 2 * n)
    {y : ℝ} (hly : (lo : ℝ) ≤ y) (hyh : y < (hi : ℝ)) :
    ∃ r : ℕ, r.Prime ∧ y < r ∧ ((r : ℝ) - y) * (Real.log y) ^ 2 ≤ (1 / 5000) * y := by
  have hloR : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hy₁ : (1 : ℝ) ≤ y := hloR.trans hly
  have hy₀ : (0 : ℝ) ≤ y := (by norm_num : (0 : ℝ) ≤ 1).trans hy₁
  let n := ⌊y⌋₊
  have hn₁ : lo ≤ n := Nat.le_floor hly
  have hn₂ : n < hi := (Nat.floor_lt hy₀).2 hyh
  have hny : (n : ℝ) ≤ y := Nat.floor_le hy₀
  obtain ⟨r, hr, hnr, hgap⟩ := hprime n hn₁ hn₂
  have hyr : y < (r : ℝ) := (Nat.lt_floor_add_one y).trans_le
    (by exact_mod_cast (Nat.succ_le_of_lt hnr))
  have hl : Real.log y ≤ (k : ℝ) / d :=
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) hy₁) hyh.le).trans hlog
  have hlogs : Real.log y ^ 2 ≤ ((k : ℝ) / d) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg hy₁) hl 2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hgapR : 5000 * (k : ℝ) ^ 2 * ((r : ℝ) - n) ≤ (d : ℝ) ^ 2 * n := by
    have h : 5000 * (k : ℝ) ^ 2 * ((r - n : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 * n := by
      exact_mod_cast hgap
    simpa only [Nat.cast_sub hnr.le] using h
  have hcon : ((r : ℝ) - n) * ((k : ℝ) / d) ^ 2 ≤ (1 / 5000) * n := by
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos hdR _)).2
    nlinarith only [hgapR]
  refine ⟨r, hr, hyr, ?_⟩
  calc
    ((r : ℝ) - y) * Real.log y ^ 2 ≤ ((r : ℝ) - y) * ((k : ℝ) / d) ^ 2 :=
      mul_le_mul_of_nonneg_left hlogs (sub_nonneg.mpr hyr.le)
    _ ≤ ((r : ℝ) - n) * ((k : ℝ) / d) ^ 2 :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left hny _) (sq_nonneg _)
    _ ≤ (1 / 5000) * n := hcon
    _ ≤ (1 / 5000) * y := mul_le_mul_of_nonneg_left hny (by norm_num)

private theorem fractional_log_bound : Real.log (620000000 : ℝ) ≤ 81 / 4 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).2
  apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le
    (by decide : (4 : ℕ) ≠ 0)).1
  have h : Real.exp (81 / 4 : ℝ) ^ 4 = Real.exp 81 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h]
  exact (show (620000000 : ℝ) ^ 4 ≤ (2.7182818283 : ℝ) ^ 81 by norm_num).trans
    (exp_bound_nat 81)

def H1 : Prop := ∀ n : ℕ, 468991632 ≤ n → n < 485000000 →
  ∃ r : ℕ, r.Prime ∧ n < r ∧
    (if n < 468991867 then 5000 * 1997 ^ 2 * (r - n) ≤ 100 ^ 2 * n
      else 5000 * 20 ^ 2 * (r - n) ≤ n)

def H2 : Prop := ∀ n : ℕ, 485000000 ≤ n → n < 1318000000 →
  ∃ r : ℕ, r.Prime ∧ n < r ∧
    (if n < 620000000 then 5000 * 81 ^ 2 * (r - n) ≤ 4 ^ 2 * n
      else 5000 * 21 ^ 2 * (r - n) ≤ n)

def H3 : Prop := ∀ n : ℕ, 1318000000 ≤ n → n < 3584000000 →
  ∃ r : ℕ, r.Prime ∧ n < r ∧ 5000 * 22 ^ 2 * (r - n) ≤ n

def H4 : Prop := ∀ n : ℕ, 3584000000 ≤ n → n < 10726905042 →
  ∃ r : ℕ, r.Prime ∧ n < r ∧
    (if n < 9744000000 then 5000 * 23 ^ 2 * (r - n) ≤ n
      else 5000 * 24 ^ 2 * (r - n) ≤ n)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 y hylo hyhi
  by_cases ha : y < 485000000
  · by_cases hb : y < 468991867
    · refine interval_of_integer_bound (lo := 468991632) (hi := 468991867) (k := 1997) (d := 100) (by decide) (by decide)
        (by simpa using first_log_bound) ?_ hylo hb
      intro n hn hlo
      obtain ⟨r, hr, hnr, hgap⟩ := h1 n hn (hlo.trans (by decide))
      exact ⟨r, hr, hnr, by simpa only [if_pos hlo] using hgap⟩
    · refine interval_of_integer_bound (lo := 468991867) (hi := 485000000) (k := 20) (d := 1) (by decide) (by decide)
        (by simpa using log_bound_nat (b := 485000000) (by norm_num) 20 (by norm_num))
        ?_ (le_of_not_gt hb) ha
      intro n hn hlo
      obtain ⟨r, hr, hnr, hgap⟩ := h1 n ((by decide : 468991632 ≤ 468991867).trans hn) hlo
      exact ⟨r, hr, hnr, by simpa only [if_neg (not_lt_of_ge hn), one_pow, one_mul] using hgap⟩
  by_cases hb : y < 1318000000
  · by_cases hc : y < 620000000
    · refine interval_of_integer_bound (lo := 485000000) (hi := 620000000) (k := 81) (d := 4) (by decide) (by decide)
        (by simpa using fractional_log_bound) ?_ (le_of_not_gt ha) hc
      intro n hn hlo
      obtain ⟨r, hr, hnr, hgap⟩ := h2 n hn (hlo.trans (by decide))
      exact ⟨r, hr, hnr, by simpa only [if_pos hlo] using hgap⟩
    · refine interval_of_integer_bound (lo := 620000000) (hi := 1318000000) (k := 21) (d := 1) (by decide) (by decide)
        (by simpa using log_bound_nat (b := 1318000000) (by norm_num) 21 (by norm_num))
        ?_ (le_of_not_gt hc) hb
      intro n hn hlo
      obtain ⟨r, hr, hnr, hgap⟩ := h2 n ((by decide : 485000000 ≤ 620000000).trans hn) hlo
      exact ⟨r, hr, hnr, by simpa only [if_neg (not_lt_of_ge hn), one_pow, one_mul] using hgap⟩
  by_cases hc : y < 3584000000
  · refine interval_of_integer_bound (lo := 1318000000) (hi := 3584000000) (k := 22) (d := 1) (by decide) (by decide)
      (by simpa using log_bound_nat (b := 3584000000) (by norm_num) 22 (by norm_num))
      ?_ (le_of_not_gt hb) hc
    simpa only [one_pow, one_mul] using h3
  by_cases hd : y < 9744000000
  · refine interval_of_integer_bound (lo := 3584000000) (hi := 9744000000) (k := 23) (d := 1) (by decide) (by decide)
      (by simpa using log_bound_nat (b := 9744000000) (by norm_num) 23 (by norm_num))
      ?_ (le_of_not_gt hc) hd
    intro n hn hlo
    obtain ⟨r, hr, hnr, hgap⟩ := h4 n hn (hlo.trans (by decide))
    exact ⟨r, hr, hnr, by simpa only [if_pos hlo, one_pow, one_mul] using hgap⟩
  · refine interval_of_integer_bound (lo := 9744000000) (hi := 10726905042) (k := 24) (d := 1) (by decide) (by decide)
      (by simpa using log_bound_nat (b := 10726905042) (by norm_num) 24 (by norm_num))
      ?_ (le_of_not_gt hd) (hyhi.trans_lt (by norm_num))
    intro n hn hlo
    obtain ⟨r, hr, hnr, hgap⟩ := h4 n ((by decide : 3584000000 ≤ 9744000000).trans hn) hlo
    exact ⟨r, hr, hnr, by simpa only [if_neg (not_lt_of_ge hn), one_pow, one_mul] using hgap⟩

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H3_R1
