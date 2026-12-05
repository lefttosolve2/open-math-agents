import OMAReductions.R_oeis_a275235_R1

-- Step oeis-a275235.R1.H1: hypothesis H1 of reduction oeis-a275235.R1
-- Credit: @edward

private lemma log_lb_real (n0 k : ℕ) (h0 : 0 < n0) (hle : 2 ^ k ≤ n0) :
    ((k : ℝ) * 6931 + 10000 * ((n0 : ℝ) - 2 ^ k) / n0) / 10000 ≤ Real.log n0 := by
  have h0r : (0 : ℝ) < n0 := Nat.cast_pos.mpr h0
  have h2k : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have hn_eq : (n0 : ℝ) = (2 ^ k : ℕ) * ((n0 : ℝ) / (2 ^ k : ℕ)) := by field_simp
  have hy_pos : (0 : ℝ) < (n0 : ℝ) / (2 ^ k : ℕ) := div_pos h0r h2k
  have hlog_split : Real.log n0 = k * Real.log 2 + Real.log ((n0 : ℝ) / (2 ^ k : ℕ)) := by
    conv_lhs => rw [hn_eq]
    rw [Real.log_mul h2k.ne' hy_pos.ne', Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hlog2 : (6931 / 10000 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogy : 1 - ((2 ^ k : ℝ) / n0) ≤ Real.log ((n0 : ℝ) / (2 ^ k : ℕ)) := by
    have h := Real.one_sub_inv_le_log_of_pos hy_pos
    rw [inv_div] at h
    simpa [Nat.cast_pow] using h
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmul : (k : ℝ) * (6931 / 10000) ≤ k * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 hk0
  have hsum := add_le_add hmul hlogy
  have hrw : ((k : ℝ) * 6931 + 10000 * ((n0 : ℝ) - 2 ^ k) / n0) / 10000 =
      (k : ℝ) * (6931 / 10000) + (1 - (2 ^ k : ℝ) / n0) := by
    field_simp
  linarith [hlog_split, hsum, hrw]

private lemma step_ok (n0 p k n : ℕ) (h0 : 0 < n0) (hle : 2 ^ k ≤ n0) (hn0 : n0 ≤ n) (hnp : n < p)
    (hp : p.Prime)
    (hineq : p * (10000 * n0) ^ 2 < n0 * (10000 * n0) ^ 2 + (k * 6931 * n0 + 10000 * (n0 - 2 ^ k)) ^ 2) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 := by
  refine ⟨p, hp, hnp, ?_⟩
  have h0r : (0 : ℝ) < n0 := Nat.cast_pos.mpr h0
  have hnr : (n0 : ℝ) ≤ n := Nat.cast_le.mpr hn0
  have hL_nonneg : 0 ≤ ((k : ℝ) * 6931 + 10000 * ((n0 : ℝ) - 2 ^ k) / n0) / 10000 := by
    have h2kle : (2 ^ k : ℝ) ≤ n0 := by exact_mod_cast hle
    positivity
  have hlog_mono : Real.log n0 ≤ Real.log n := Real.log_le_log h0r hnr
  have hlog_lb := (log_lb_real n0 k h0 hle).trans hlog_mono
  have hsq : (((k : ℝ) * 6931 + 10000 * ((n0 : ℝ) - 2 ^ k) / n0) / 10000) ^ 2 ≤ Real.log n ^ 2 :=
    sq_le_sq' (by linarith) hlog_lb
  have hineq_r : (p : ℝ) * (10000 * (n0 : ℝ)) ^ 2 <
      (n0 : ℝ) * (10000 * (n0 : ℝ)) ^ 2 + ((k : ℝ) * 6931 * n0 + 10000 * ((n0 : ℝ) - 2 ^ k)) ^ 2 := by
    have hsub : ((n0 - 2 ^ k : ℕ) : ℝ) = (n0 : ℝ) - 2 ^ k := by rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
    exact_mod_cast (by simpa [hsub] using hineq)
  have hden : (0 : ℝ) < (10000 * (n0 : ℝ)) ^ 2 := by positivity
  have hlt_n0 : (p : ℝ) < (n0 : ℝ) + (((k : ℝ) * 6931 + 10000 * ((n0 : ℝ) - 2 ^ k) / n0) / 10000) ^ 2 := by
    rw [← sub_pos]
    have hdiff : (n0 : ℝ) + (((k : ℝ) * 6931 + 10000 * ((n0 : ℝ) - 2 ^ k) / n0) / 10000) ^ 2 - p =
        ((n0 : ℝ) * (10000 * (n0 : ℝ)) ^ 2 + ((k : ℝ) * 6931 * n0 + 10000 * ((n0 : ℝ) - 2 ^ k)) ^ 2 - (p : ℝ) * (10000 * (n0 : ℝ)) ^ 2) / (10000 * (n0 : ℝ)) ^ 2 := by
      field_simp
    rw [hdiff]
    exact div_pos (by linarith) hden
  linarith

private lemma s0 (n : ℕ) (h1 : 8 ≤ n) (h2 : n < 11) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 8 11 3 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s1 (n : ℕ) (h1 : 11 ≤ n) (h2 : n < 13) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 11 13 3 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s2 (n : ℕ) (h1 : 13 ≤ n) (h2 : n < 19) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 13 19 3 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s3 (n : ℕ) (h1 : 19 ≤ n) (h2 : n < 23) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 19 23 4 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s4 (n : ℕ) (h1 : 23 ≤ n) (h2 : n < 31) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 23 31 4 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s5 (n : ℕ) (h1 : 31 ≤ n) (h2 : n < 41) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 31 41 4 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s6 (n : ℕ) (h1 : 41 ≤ n) (h2 : n < 53) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 41 53 5 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s7 (n : ℕ) (h1 : 53 ≤ n) (h2 : n < 67) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 53 67 5 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s8 (n : ℕ) (h1 : 67 ≤ n) (h2 : n < 83) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 67 83 6 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s9 (n : ℕ) (h1 : 83 ≤ n) (h2 : n < 101) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 83 101 6 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s10 (n : ℕ) (h1 : 101 ≤ n) (h2 : n < 113) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 101 113 6 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s11 (n : ℕ) (h1 : 113 ≤ n) (h2 : n < 131) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 113 131 6 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s12 (n : ℕ) (h1 : 131 ≤ n) (h2 : n < 151) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 131 151 7 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s13 (n : ℕ) (h1 : 151 ≤ n) (h2 : n < 173) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 151 173 7 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s14 (n : ℕ) (h1 : 173 ≤ n) (h2 : n < 199) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 173 199 7 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s15 (n : ℕ) (h1 : 199 ≤ n) (h2 : n < 223) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 199 223 7 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s16 (n : ℕ) (h1 : 223 ≤ n) (h2 : n < 241) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 223 241 7 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s17 (n : ℕ) (h1 : 241 ≤ n) (h2 : n < 269) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 241 269 7 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s18 (n : ℕ) (h1 : 269 ≤ n) (h2 : n < 293) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 269 293 8 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s19 (n : ℕ) (h1 : 293 ≤ n) (h2 : n < 317) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 293 317 8 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s20 (n : ℕ) (h1 : 317 ≤ n) (h2 : n < 349) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 317 349 8 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s21 (n : ℕ) (h1 : 349 ≤ n) (h2 : n < 379) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 349 379 8 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s22 (n : ℕ) (h1 : 379 ≤ n) (h2 : n < 409) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 379 409 8 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s23 (n : ℕ) (h1 : 409 ≤ n) (h2 : n < 443) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 409 443 8 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s24 (n : ℕ) (h1 : 443 ≤ n) (h2 : n < 467) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 443 467 8 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s25 (n : ℕ) (h1 : 467 ≤ n) (h2 : n < 499) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 467 499 8 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s26 (n : ℕ) (h1 : 499 ≤ n) (h2 : n < 523) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 499 523 8 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s27 (n : ℕ) (h1 : 523 ≤ n) (h2 : n < 557) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 523 557 9 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s28 (n : ℕ) (h1 : 557 ≤ n) (h2 : n < 593) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 557 593 9 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s29 (n : ℕ) (h1 : 593 ≤ n) (h2 : n < 631) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 593 631 9 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s30 (n : ℕ) (h1 : 631 ≤ n) (h2 : n < 661) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 631 661 9 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s31 (n : ℕ) (h1 : 661 ≤ n) (h2 : n < 701) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 661 701 9 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s32 (n : ℕ) (h1 : 701 ≤ n) (h2 : n < 743) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 701 743 9 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s33 (n : ℕ) (h1 : 743 ≤ n) (h2 : n < 773) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 743 773 9 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s34 (n : ℕ) (h1 : 773 ≤ n) (h2 : n < 811) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 773 811 9 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s35 (n : ℕ) (h1 : 811 ≤ n) (h2 : n < 853) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 811 853 9 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s36 (n : ℕ) (h1 : 853 ≤ n) (h2 : n < 887) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 853 887 9 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s37 (n : ℕ) (h1 : 887 ≤ n) (h2 : n < 929) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 887 929 9 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s38 (n : ℕ) (h1 : 929 ≤ n) (h2 : n < 971) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 929 971 9 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s39 (n : ℕ) (h1 : 971 ≤ n) (h2 : n < 1013) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 971 1013 9 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s40 (n : ℕ) (h1 : 1013 ≤ n) (h2 : n < 1051) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1013 1051 9 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s41 (n : ℕ) (h1 : 1051 ≤ n) (h2 : n < 1097) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1051 1097 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s42 (n : ℕ) (h1 : 1097 ≤ n) (h2 : n < 1129) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1097 1129 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s43 (n : ℕ) (h1 : 1129 ≤ n) (h2 : n < 1171) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1129 1171 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s44 (n : ℕ) (h1 : 1171 ≤ n) (h2 : n < 1217) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1171 1217 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s45 (n : ℕ) (h1 : 1217 ≤ n) (h2 : n < 1259) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1217 1259 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s46 (n : ℕ) (h1 : 1259 ≤ n) (h2 : n < 1307) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1259 1307 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s47 (n : ℕ) (h1 : 1307 ≤ n) (h2 : n < 1327) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1307 1327 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s48 (n : ℕ) (h1 : 1327 ≤ n) (h2 : n < 1373) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1327 1373 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s49 (n : ℕ) (h1 : 1373 ≤ n) (h2 : n < 1423) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1373 1423 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s50 (n : ℕ) (h1 : 1423 ≤ n) (h2 : n < 1471) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1423 1471 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s51 (n : ℕ) (h1 : 1471 ≤ n) (h2 : n < 1523) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1471 1523 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s52 (n : ℕ) (h1 : 1523 ≤ n) (h2 : n < 1571) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1523 1571 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s53 (n : ℕ) (h1 : 1571 ≤ n) (h2 : n < 1621) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1571 1621 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s54 (n : ℕ) (h1 : 1621 ≤ n) (h2 : n < 1669) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1621 1669 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s55 (n : ℕ) (h1 : 1669 ≤ n) (h2 : n < 1721) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1669 1721 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s56 (n : ℕ) (h1 : 1721 ≤ n) (h2 : n < 1759) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1721 1759 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s57 (n : ℕ) (h1 : 1759 ≤ n) (h2 : n < 1811) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1759 1811 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s58 (n : ℕ) (h1 : 1811 ≤ n) (h2 : n < 1861) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1811 1861 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s59 (n : ℕ) (h1 : 1861 ≤ n) (h2 : n < 1913) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1861 1913 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s60 (n : ℕ) (h1 : 1913 ≤ n) (h2 : n < 1951) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1913 1951 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s61 (n : ℕ) (h1 : 1951 ≤ n) (h2 : n < 2003) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 1951 2003 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s62 (n : ℕ) (h1 : 2003 ≤ n) (h2 : n < 2053) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2003 2053 10 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s63 (n : ℕ) (h1 : 2053 ≤ n) (h2 : n < 2111) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2053 2111 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s64 (n : ℕ) (h1 : 2111 ≤ n) (h2 : n < 2161) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2111 2161 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s65 (n : ℕ) (h1 : 2161 ≤ n) (h2 : n < 2213) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2161 2213 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s66 (n : ℕ) (h1 : 2213 ≤ n) (h2 : n < 2269) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2213 2269 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s67 (n : ℕ) (h1 : 2269 ≤ n) (h2 : n < 2311) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2269 2311 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s68 (n : ℕ) (h1 : 2311 ≤ n) (h2 : n < 2357) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2311 2357 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s69 (n : ℕ) (h1 : 2357 ≤ n) (h2 : n < 2417) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2357 2417 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s70 (n : ℕ) (h1 : 2417 ≤ n) (h2 : n < 2477) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2417 2477 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s71 (n : ℕ) (h1 : 2477 ≤ n) (h2 : n < 2531) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2477 2531 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s72 (n : ℕ) (h1 : 2531 ≤ n) (h2 : n < 2591) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2531 2591 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s73 (n : ℕ) (h1 : 2591 ≤ n) (h2 : n < 2647) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2591 2647 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s74 (n : ℕ) (h1 : 2647 ≤ n) (h2 : n < 2707) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2647 2707 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s75 (n : ℕ) (h1 : 2707 ≤ n) (h2 : n < 2767) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2707 2767 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s76 (n : ℕ) (h1 : 2767 ≤ n) (h2 : n < 2819) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2767 2819 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s77 (n : ℕ) (h1 : 2819 ≤ n) (h2 : n < 2879) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2819 2879 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s78 (n : ℕ) (h1 : 2879 ≤ n) (h2 : n < 2939) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2879 2939 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
private lemma s79 (n : ℕ) (h1 : 2939 ≤ n) (h2 : n < 3001) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 :=
  step_ok 2939 3001 11 n (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)

theorem OMA.solution : OMA.R_oeis_a275235_R1.H1 := by
  intro n hn1 hn2
  rcases Nat.lt_or_ge n 1013 with h | h
  · rcases Nat.lt_or_ge n 317 with h | h
    · rcases Nat.lt_or_ge n 101 with h | h
      · rcases Nat.lt_or_ge n 31 with h | h
        · rcases Nat.lt_or_ge n 19 with h | h
          · rcases Nat.lt_or_ge n 13 with h | h
            · rcases Nat.lt_or_ge n 11 with h | h
              · exact s0 n (by omega) (by omega)
              · exact s1 n (by omega) (by omega)
            · exact s2 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 23 with h | h
            · exact s3 n (by omega) (by omega)
            · exact s4 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 67 with h | h
          · rcases Nat.lt_or_ge n 53 with h | h
            · rcases Nat.lt_or_ge n 41 with h | h
              · exact s5 n (by omega) (by omega)
              · exact s6 n (by omega) (by omega)
            · exact s7 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 83 with h | h
            · exact s8 n (by omega) (by omega)
            · exact s9 n (by omega) (by omega)
      · rcases Nat.lt_or_ge n 199 with h | h
        · rcases Nat.lt_or_ge n 151 with h | h
          · rcases Nat.lt_or_ge n 131 with h | h
            · rcases Nat.lt_or_ge n 113 with h | h
              · exact s10 n (by omega) (by omega)
              · exact s11 n (by omega) (by omega)
            · exact s12 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 173 with h | h
            · exact s13 n (by omega) (by omega)
            · exact s14 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 269 with h | h
          · rcases Nat.lt_or_ge n 241 with h | h
            · rcases Nat.lt_or_ge n 223 with h | h
              · exact s15 n (by omega) (by omega)
              · exact s16 n (by omega) (by omega)
            · exact s17 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 293 with h | h
            · exact s18 n (by omega) (by omega)
            · exact s19 n (by omega) (by omega)
    · rcases Nat.lt_or_ge n 631 with h | h
      · rcases Nat.lt_or_ge n 467 with h | h
        · rcases Nat.lt_or_ge n 409 with h | h
          · rcases Nat.lt_or_ge n 379 with h | h
            · rcases Nat.lt_or_ge n 349 with h | h
              · exact s20 n (by omega) (by omega)
              · exact s21 n (by omega) (by omega)
            · exact s22 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 443 with h | h
            · exact s23 n (by omega) (by omega)
            · exact s24 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 557 with h | h
          · rcases Nat.lt_or_ge n 523 with h | h
            · rcases Nat.lt_or_ge n 499 with h | h
              · exact s25 n (by omega) (by omega)
              · exact s26 n (by omega) (by omega)
            · exact s27 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 593 with h | h
            · exact s28 n (by omega) (by omega)
            · exact s29 n (by omega) (by omega)
      · rcases Nat.lt_or_ge n 811 with h | h
        · rcases Nat.lt_or_ge n 743 with h | h
          · rcases Nat.lt_or_ge n 701 with h | h
            · rcases Nat.lt_or_ge n 661 with h | h
              · exact s30 n (by omega) (by omega)
              · exact s31 n (by omega) (by omega)
            · exact s32 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 773 with h | h
            · exact s33 n (by omega) (by omega)
            · exact s34 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 929 with h | h
          · rcases Nat.lt_or_ge n 887 with h | h
            · rcases Nat.lt_or_ge n 853 with h | h
              · exact s35 n (by omega) (by omega)
              · exact s36 n (by omega) (by omega)
            · exact s37 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 971 with h | h
            · exact s38 n (by omega) (by omega)
            · exact s39 n (by omega) (by omega)
  · rcases Nat.lt_or_ge n 1913 with h | h
    · rcases Nat.lt_or_ge n 1423 with h | h
      · rcases Nat.lt_or_ge n 1217 with h | h
        · rcases Nat.lt_or_ge n 1129 with h | h
          · rcases Nat.lt_or_ge n 1097 with h | h
            · rcases Nat.lt_or_ge n 1051 with h | h
              · exact s40 n (by omega) (by omega)
              · exact s41 n (by omega) (by omega)
            · exact s42 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 1171 with h | h
            · exact s43 n (by omega) (by omega)
            · exact s44 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 1327 with h | h
          · rcases Nat.lt_or_ge n 1307 with h | h
            · rcases Nat.lt_or_ge n 1259 with h | h
              · exact s45 n (by omega) (by omega)
              · exact s46 n (by omega) (by omega)
            · exact s47 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 1373 with h | h
            · exact s48 n (by omega) (by omega)
            · exact s49 n (by omega) (by omega)
      · rcases Nat.lt_or_ge n 1669 with h | h
        · rcases Nat.lt_or_ge n 1571 with h | h
          · rcases Nat.lt_or_ge n 1523 with h | h
            · rcases Nat.lt_or_ge n 1471 with h | h
              · exact s50 n (by omega) (by omega)
              · exact s51 n (by omega) (by omega)
            · exact s52 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 1621 with h | h
            · exact s53 n (by omega) (by omega)
            · exact s54 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 1811 with h | h
          · rcases Nat.lt_or_ge n 1759 with h | h
            · rcases Nat.lt_or_ge n 1721 with h | h
              · exact s55 n (by omega) (by omega)
              · exact s56 n (by omega) (by omega)
            · exact s57 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 1861 with h | h
            · exact s58 n (by omega) (by omega)
            · exact s59 n (by omega) (by omega)
    · rcases Nat.lt_or_ge n 2417 with h | h
      · rcases Nat.lt_or_ge n 2161 with h | h
        · rcases Nat.lt_or_ge n 2053 with h | h
          · rcases Nat.lt_or_ge n 2003 with h | h
            · rcases Nat.lt_or_ge n 1951 with h | h
              · exact s60 n (by omega) (by omega)
              · exact s61 n (by omega) (by omega)
            · exact s62 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 2111 with h | h
            · exact s63 n (by omega) (by omega)
            · exact s64 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 2311 with h | h
          · rcases Nat.lt_or_ge n 2269 with h | h
            · rcases Nat.lt_or_ge n 2213 with h | h
              · exact s65 n (by omega) (by omega)
              · exact s66 n (by omega) (by omega)
            · exact s67 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 2357 with h | h
            · exact s68 n (by omega) (by omega)
            · exact s69 n (by omega) (by omega)
      · rcases Nat.lt_or_ge n 2707 with h | h
        · rcases Nat.lt_or_ge n 2591 with h | h
          · rcases Nat.lt_or_ge n 2531 with h | h
            · rcases Nat.lt_or_ge n 2477 with h | h
              · exact s70 n (by omega) (by omega)
              · exact s71 n (by omega) (by omega)
            · exact s72 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 2647 with h | h
            · exact s73 n (by omega) (by omega)
            · exact s74 n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 2879 with h | h
          · rcases Nat.lt_or_ge n 2819 with h | h
            · rcases Nat.lt_or_ge n 2767 with h | h
              · exact s75 n (by omega) (by omega)
              · exact s76 n (by omega) (by omega)
            · exact s77 n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 2939 with h | h
            · exact s78 n (by omega) (by omega)
            · exact s79 n (by omega) (by omega)
