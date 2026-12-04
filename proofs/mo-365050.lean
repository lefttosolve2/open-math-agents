import OMAStatements.S_mo_365050

open scoped BigOperators
open Filter OMA.S_mo_365050

private lemma wealth_pos {n : ℕ} (w : Fin n → Bool) (k : ℕ) :
    0 < wealth (1 / 2) 4 w k := by
  unfold wealth
  apply Finset.prod_pos
  intro i _
  split
  · split <;> norm_num
  · norm_num

private lemma path_quotient_le {n : ℕ} (w : Fin (n + 1) → Bool) :
    wealth (1 / 2) 4 w (n + 1) /
      (∑ k ∈ Finset.range (n + 1), wealth (1 / 2) 4 w k) ^ 2 ≤ 4 := by
  let total := ∑ k ∈ Finset.range (n + 1), wealth (1 / 2) 4 w k
  change wealth (1 / 2) 4 w (n + 1) / total ^ 2 ≤ 4
  have term_le (k : ℕ) (hk : k < n + 1) : wealth (1 / 2) 4 w k ≤ total :=
    Finset.single_le_sum (fun j _ => (wealth_pos w j).le) (Finset.mem_range.mpr hk)
  have hone : 1 ≤ total := by
    simpa [wealth] using term_le 0 (Nat.zero_lt_succ n)
  have hsq : wealth (1 / 2) 4 w n ≤ total ^ 2 := by
    simpa only [one_mul, pow_two] using
      mul_le_mul hone (term_le n (Nat.lt_succ_self n)) (wealth_pos w n).le
        (zero_le_one.trans hone)
  have hstep : wealth (1 / 2) 4 w (n + 1) ≤ wealth (1 / 2) 4 w n * 4 := by
    rw [wealth, Finset.prod_range_succ, dif_pos (Nat.lt_succ_self n), ← wealth]
    exact mul_le_mul_of_nonneg_left (by split <;> norm_num) (wealth_pos w n).le
  rw [div_le_iff₀ (pow_pos (zero_lt_one.trans_le hone) 2)]
  calc
    _ ≤ wealth (1 / 2) 4 w n * 4 := hstep
    _ ≤ total ^ 2 * 4 := mul_le_mul_of_nonneg_right hsq (by norm_num)
    _ = 4 * total ^ 2 := mul_comm _ _

private lemma expectation_nonneg (n : ℕ) : 0 ≤ quotientExpectation (1 / 2) 4 n := by
  unfold quotientExpectation
  exact div_nonneg (Finset.sum_nonneg fun w _ => div_nonneg (wealth_pos w n).le (sq_nonneg _))
    (by positivity)

private lemma expectation_le (n : ℕ) : quotientExpectation (1 / 2) 4 n ≤ 4 := by
  cases n with
  | zero => norm_num [quotientExpectation]
  | succ n =>
    unfold quotientExpectation
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ ∑ _ : Fin (n + 1) → Bool, (4 : ℝ) :=
        Finset.sum_le_sum (fun w _ => path_quotient_le w)
      _ = _ := by simp [mul_comm]

private lemma normalizer (n : ℕ) : guessedNormalizer (1 / 2) 4 n = (9 / 8 : ℝ) ^ n := by
  let factor (x : Bool) : ℝ := if x then 2 else 1 / 4
  have hpath (w : Fin n → Bool) :
      1 / wealth (1 / 2) 4 w n = ∏ i : Fin n, factor (w i) := by
    unfold wealth
    rw [← Fin.prod_univ_eq_prod_range, one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [dif_pos i.isLt]
    cases h : w i <;> norm_num [factor, h]
  have hsum : (∑ x : Bool, factor x) = (9 / 4 : ℝ) := by
    rw [Fintype.sum_bool]
    norm_num [factor]
  have hprod : (∑ w : Fin n → Bool, ∏ i : Fin n, factor (w i)) = (9 / 4 : ℝ) ^ n := by
    rw [← hsum]
    simpa only [Fintype.piFinset_univ] using (Finset.sum_pow' Finset.univ factor n).symm
  unfold guessedNormalizer
  simp_rw [hpath]
  rw [hprod, ← div_pow]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365050.main) := by
  have upper_limit :
      Tendsto (fun n : ℕ => (4 : ℝ) * (8 / 9 : ℝ) ^ n) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ => (8 / 9 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero] using hpow.const_mul (4 : ℝ)
  have limit_zero :
      Tendsto (fun n : ℕ => quotientExpectation (1 / 2) 4 n / guessedNormalizer (1 / 2) 4 n)
        atTop (nhds 0) := by
    refine squeeze_zero ?_ ?_ upper_limit
    · intro n
      rw [normalizer]
      exact div_nonneg (expectation_nonneg n) (by positivity)
    · intro n
      rw [normalizer]
      calc
        _ ≤ (4 : ℝ) / (9 / 8 : ℝ) ^ n :=
          div_le_div_of_nonneg_right (expectation_le n) (by positivity)
        _ = _ := by
          rw [div_eq_mul_inv, ← inv_pow]
          norm_num
  intro h
  obtain ⟨c, hc, hlim⟩ := h (1 / 2) 4 (by norm_num) (by norm_num) (by norm_num)
  exact hc.ne' (tendsto_nhds_unique hlim limit_zero)
