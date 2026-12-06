import OMAStatements.S_mo_376081

namespace OMA.P_mo_376081

open OMA.S_mo_376081

private theorem diff_sample (n k : ℕ) :
    forwardDiff n sample k = (-1 / 2 : ℝ)^n * sample k := by
  induction n generalizing k with
  | zero => simp [forwardDiff]
  | succ n ih =>
      simp only [forwardDiff, ih, sample]
      rw [pow_succ (-1 / 2 : ℝ) n, pow_succ (1 / 2 : ℝ) k]
      ring

private theorem newton_formula (t : ℝ) (n : ℕ) :
    newtonTerm sample t n = (-1 / 2 : ℝ)^n * binomial t n := by
  simp [newtonTerm, diff_sample, sample]

private theorem newton_step (t : ℝ) (n : ℕ) :
    newtonTerm sample t (n + 1) =
      newtonTerm sample t n * ((-1 / 2 : ℝ) * (t - n) / (n + 1)) := by
  rw [newton_formula, newton_formula, binomial, pow_succ (-1 / 2 : ℝ) n]
  ring

private theorem summable_newton (t : ℝ) : Summable (newtonTerm sample t) := by
  apply summable_of_ratio_norm_eventually_le (r := (3 / 4 : ℝ)) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |t|)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have ht : |t - (n : ℝ)| ≤ |t| + n := by
    simpa [abs_of_nonneg hn0] using abs_sub t (n : ℝ)
  have hb : ‖(-1 / 2 : ℝ) * (t - n) / (n + 1)‖ ≤ 3 / 4 := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hn1]
    norm_num only [neg_div, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 1 / 2 by norm_num)]
    apply (div_le_iff₀ hn1).mpr
    linarith
  rw [newton_step, norm_mul, mul_comm (3 / 4 : ℝ)]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

private theorem summable_cardinal (t : ℝ) : Summable (cardinalTerm sample t) := by
  have hgeom := summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  apply (hgeom.mul_left (2 : ℝ)).of_norm_bounded
  intro n
  cases n with
  | zero =>
      have h := Real.abs_sinc_le_one (Real.pi * t)
      simp only [cardinalTerm, sample, pow_zero, one_mul, mul_one, Real.norm_eq_abs]
      linarith
  | succ n =>
      rw [cardinalTerm, norm_mul, Real.norm_eq_abs (sample _), abs_of_nonneg (by
        unfold sample
        positivity)]
      unfold sample
      have h := norm_add_le (Real.sinc (Real.pi * (t - ((n : ℝ) + 1))))
        (Real.sinc (Real.pi * (t + ((n : ℝ) + 1))))
      have h₁ := Real.abs_sinc_le_one (Real.pi * (t - ((n : ℝ) + 1)))
      have h₂ := Real.abs_sinc_le_one (Real.pi * (t + ((n : ℝ) + 1)))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h
      have hsum : |Real.sinc (Real.pi * (t - ((n : ℝ) + 1))) +
          Real.sinc (Real.pi * (t + ((n : ℝ) + 1)))| ≤ 2 := by linarith
      rw [Real.norm_eq_abs]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left hsum
          (show 0 ≤ (1 / 2 : ℝ)^(n + 1) by positivity)

private theorem newton_at_neg_one (n : ℕ) :
    newtonTerm sample (-1) n = (1 / 2 : ℝ)^n := by
  induction n with
  | zero => norm_num [newtonTerm, forwardDiff, sample, binomial]
  | succ n ih =>
      rw [newton_step, ih, pow_succ (1 / 2 : ℝ) n]
      congr 1
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring

private theorem sinc_nat (m : ℕ) (hm : m ≠ 0) :
    Real.sinc (Real.pi * m) = 0 := by
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hn), mul_comm, Real.sin_nat_mul_pi]
  exact zero_div _

private theorem cardinal_at_neg_one (n : ℕ) :
    cardinalTerm sample (-1) n = if n = 1 then 1 / 2 else 0 := by
  cases n with
  | zero =>
      have h : Real.pi * (-1 : ℝ) = -(Real.pi * (1 : ℕ)) := by push_cast; ring
      rw [cardinalTerm, h, Real.sinc_neg, sinc_nat 1 (by decide)]
      norm_num
  | succ n =>
      have hminus : Real.pi * ((-1 : ℝ) - ((n : ℝ) + 1)) =
          -(Real.pi * ((n + 2 : ℕ) : ℝ)) := by push_cast; ring
      have hplus : Real.pi * ((-1 : ℝ) + ((n : ℝ) + 1)) = Real.pi * n := by ring
      have hzero : Real.sinc (Real.pi * ((n + 2 : ℕ) : ℝ)) = 0 :=
        sinc_nat (n + 2) (by omega)
      rw [cardinalTerm, hminus, hplus, Real.sinc_neg, hzero, zero_add]
      cases n with
      | zero => norm_num [sample, Real.sinc_zero]
      | succ n =>
          rw [sinc_nat (n + 1) (by omega)]
          simp

end OMA.P_mo_376081

theorem OMA.solution : type_of% @OMA.S_mo_376081.main := by
  open OMA.S_mo_376081 OMA.P_mo_376081 in
    refine ⟨fun t => ⟨summable_newton t, summable_cardinal t⟩, ?_, ?_⟩
    · simp only [newton_at_neg_one]
      rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)]
      norm_num
    · simp only [cardinal_at_neg_one]
      rw [tsum_eq_single 1]
      · simp
      · intro n hn
        simp [hn]
