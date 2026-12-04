import OMAStatements.S_oeis_a201227

open Filter

namespace OMA.S_oeis_a201227

private noncomputable def r : ℝ := 9 + 4 * Real.sqrt 5
private noncomputable def s : ℝ := 9 - 4 * Real.sqrt 5

private lemma sqrt_five_sq : (Real.sqrt 5) ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private lemma r_quadratic : r ^ 2 = 18 * r - 1 := by
  unfold r
  nlinarith [sqrt_five_sq]

private lemma s_quadratic : s ^ 2 = 18 * s - 1 := by
  unfold s
  nlinarith [sqrt_five_sq]

private lemma s_mul_r : s * r = 1 := by
  unfold s r
  nlinarith [sqrt_five_sq]

private lemma r_gt_one : 1 < r := by
  unfold r
  linarith [Real.sqrt_nonneg 5]

private lemma s_eq_div : s = 1 / r :=
  (eq_div_iff (zero_lt_one.trans r_gt_one).ne').2 s_mul_r

private lemma s_pos : 0 < s := by
  rw [s_eq_div]
  exact one_div_pos.mpr (zero_lt_one.trans r_gt_one)

private lemma s_lt_one : s < 1 := by
  rw [s_eq_div, div_lt_one (zero_lt_one.trans r_gt_one)]
  exact r_gt_one

private lemma pow_recurrence (x : ℝ) (h : x ^ 2 = 18 * x - 1) (n : ℕ) :
    x ^ (n + 3) = 19 * x ^ (n + 2) - 19 * x ^ (n + 1) + x ^ n := by
  have cube : x ^ 3 = 19 * x ^ 2 - 19 * x + 1 := by
    linear_combination (x - 1) * h
  rw [pow_add x n 3, pow_add x n 2, pow_succ x n, cube]
  ring

private noncomputable def closedForm (n : ℕ) : ℝ :=
  3375 * (-11 + (2 - Real.sqrt 5) * s ^ n + (2 + Real.sqrt 5) * r ^ n)

private lemma closedForm_recurrence (n : ℕ) :
    closedForm (n + 3) = 19 * closedForm (n + 2) - 19 * closedForm (n + 1) + closedForm n := by
  simp only [closedForm, pow_recurrence r r_quadratic n, pow_recurrence s s_quadratic n]
  ring

private lemma a_recurrence_real (n : ℕ) :
    (a (n + 4) : ℝ) = 19 * (a (n + 3) : ℝ) - 19 * (a (n + 2) : ℝ) + (a (n + 1) : ℝ) := by
  rw [show a (n + 4) = 19 * a (n + 3) - 19 * a (n + 2) + a (n + 1) from rfl]
  push_cast
  norm_num

private lemma a_eq_closedForm (n : ℕ) :
    (a (n + 1) : ℝ) = closedForm (n + 1) ∧
    (a (n + 2) : ℝ) = closedForm (n + 2) ∧
    (a (n + 3) : ℝ) = closedForm (n + 3) := by
  induction n with
  | zero =>
    have sqrt_five_fourth : (Real.sqrt 5) ^ 4 = 25 := calc
      (Real.sqrt 5) ^ 4 = ((Real.sqrt 5) ^ 2) ^ 2 := pow_mul _ 2 2
      _ = 25 := by norm_num [sqrt_five_sq]
    refine ⟨?_, ?_, ?_⟩ <;>
      norm_num [a, closedForm, s, r] <;>
      ring_nf <;>
      norm_num [sqrt_five_sq, sqrt_five_fourth]
  | succ n ih =>
    rcases ih with ⟨h₁, h₂, h₃⟩
    refine ⟨h₂, h₃, ?_⟩
    change (a (n + 4) : ℝ) = closedForm (n + 4)
    rw [a_recurrence_real, h₁, h₂, h₃, closedForm_recurrence (n + 1)]

private noncomputable def scaled (n : ℕ) : ℝ := s ^ n * (a n : ℝ)

private lemma scaled_closedForm (n : ℕ) :
    s ^ n * closedForm n =
      3375 * (-11 * s ^ n + (2 - Real.sqrt 5) * (s ^ n * s ^ n) + (2 + Real.sqrt 5)) := by
  have h : s ^ n * r ^ n = 1 := by
    rw [← mul_pow, s_mul_r, one_pow]
  unfold closedForm
  linear_combination (3375 * (2 + Real.sqrt 5)) * h

private lemma scaled_tendsto :
    Tendsto scaled atTop (nhds (3375 * (2 + Real.sqrt 5))) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one s_pos.le s_lt_one
  have h₁ := (tendsto_const_nhds (x := (-11 : ℝ))).mul hp
  have h₂ := (tendsto_const_nhds (x := (2 - Real.sqrt 5))).mul (hp.mul hp)
  have hsum := (h₁.add h₂).add (tendsto_const_nhds (x := (2 + Real.sqrt 5)))
  have h : Tendsto (fun n : ℕ => s ^ n * closedForm n) atTop (nhds (3375 * (2 + Real.sqrt 5))) := by
    simpa only [scaled_closedForm, mul_zero, zero_add] using
      (tendsto_const_nhds (x := (3375 : ℝ))).mul hsum
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  cases n with
  | zero => omega
  | succ n => rw [scaled, (a_eq_closedForm n).1]

end OMA.S_oeis_a201227

open OMA.S_oeis_a201227

theorem OMA.solution : type_of% @OMA.S_oeis_a201227.main := by
  change Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) atTop (nhds r)
  have hc : (3375 * (2 + Real.sqrt 5) : ℝ) ≠ 0 := by positivity
  have hshift := (tendsto_add_atTop_iff_nat 1).2 scaled_tendsto
  have h := ((tendsto_const_nhds (x := r)).mul hshift).div scaled_tendsto hc
  rw [mul_div_cancel_right₀ _ hc] at h
  refine h.congr fun n => ?_
  change r * (s ^ (n + 1) * (a (n + 1) : ℝ)) / (s ^ n * (a n : ℝ)) =
    (a (n + 1) : ℝ) / (a n : ℝ)
  have hmul : r * (s ^ (n + 1) * (a (n + 1) : ℝ)) = s ^ n * (a (n + 1) : ℝ) := by
    calc
      _ = (s * r) * (s ^ n * (a (n + 1) : ℝ)) := by
        rw [pow_succ]
        ring
      _ = _ := by rw [s_mul_r, one_mul]
  rw [hmul, mul_div_mul_left _ _ (pow_ne_zero _ s_pos.ne')]
