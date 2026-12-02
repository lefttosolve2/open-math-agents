import OMAStatements.S_arxiv_2012_05118

namespace OMA.X_arxiv_2012_05118

open MeasureTheory Set intervalIntegral
open scoped Interval

private noncomputable def remainder (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x^(2*n)/(1+x)

private theorem integrable_remainder (n : ℕ) :
    IntervalIntegrable (fun x : ℝ => x^(2*n)/(1+x)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  apply ((continuous_id.pow _).continuousOn).div (continuous_const.add continuous_id).continuousOn
  intro x hx
  change 1+x ≠ 0
  linarith [hx.1]

private theorem integrable_pow (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => x^k) volume 0 1 :=
  (continuous_id.pow k).intervalIntegrable _ _

private theorem integral_unit_pow (k : ℕ) :
    (∫ x in (0 : ℝ)..1, x^k) = 1 / ((k : ℝ)+1) := by
  rw [integral_pow]
  simp

private theorem remainder_step (n : ℕ) :
    remainder n - remainder (n+1) = 1/(2*(n : ℝ)+1) - 1/(2*(n : ℝ)+2) := by
  unfold remainder
  rw [← integral_sub (integrable_remainder n) (integrable_remainder (n+1))]
  calc
    _ = ∫ x in (0 : ℝ)..1, x^(2*n) - x^(2*n+1) := by
      apply integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have h : 0 < 1+x := by linarith [hx.1]
      change x^(2*n)/(1+x)-x^(2*(n+1))/(1+x) = x^(2*n)-x^(2*n+1)
      rw [show 2*(n+1) = 2*n+1+1 by omega, pow_succ x (2*n+1), pow_succ x (2*n)]
      field_simp
      ring
    _ = _ := by
      rw [integral_sub (integrable_pow (2*n)) (integrable_pow (2*n+1)),
        integral_unit_pow, integral_unit_pow]
      push_cast
      ring

private theorem harmonic_step (n : ℕ) :
    (harmonic (n+1) : ℝ) = (harmonic n : ℝ) + 1/((n : ℝ)+1) := by
  rw [harmonic_succ]
  push_cast
  simp [one_div]

private theorem half_harmonic (n : ℕ) :
    (harmonic (2*n) : ℝ) - (harmonic n : ℝ) = Real.log 2 - remainder n := by
  induction n with
  | zero =>
    have h' : remainder 0 = Real.log 2 := by
      unfold remainder
      norm_num
    simp [h']
  | succ n ih =>
    have hs := remainder_step n
    rw [show 2*(n+1) = (2*n+1)+1 by omega, harmonic_step (2*n+1),
      harmonic_step (2*n), harmonic_step n]
    push_cast
    have he : 1/(2*(n : ℝ)+2) + 1/(2*(n : ℝ)+2) = 1/((n : ℝ)+1) := by
      field_simp
      ring
    rw [show 2*(n : ℝ)+1+1 = 2*(n : ℝ)+2 by ring]
    linarith only [ih, hs, he]

private theorem remainder_upper (n : ℕ) :
    remainder n ≤ 1/(2*(n : ℝ)+1) - (1/2)/(2*(n : ℝ)+2) := by
  have hg : Continuous (fun x : ℝ => x^(2*n)-(1/2)*x^(2*n+1)) := by fun_prop
  have h := integral_mono_on zero_le_one (integrable_remainder n)
    (hg.intervalIntegrable 0 1) (fun x hx => by
      have h₀ := hx.1
      have h₁ := hx.2
      change x^(2*n)/(1+x) ≤ x^(2*n)-(1/2)*x^(2*n+1)
      rw [pow_succ]
      have hf : x^(2*n)-1/2*(x^(2*n)*x) = x^(2*n)*(1-x/2) := by ring
      rw [hf]
      apply (div_le_iff₀ (by positivity : 0 < 1+x)).2
      have ht : 0 ≤ x*(1-x) := mul_nonneg h₀ (sub_nonneg.2 h₁)
      have hmul := mul_nonneg (pow_nonneg h₀ (2*n)) ht
      nlinarith only [hmul])
  unfold remainder
  refine h.trans_eq ?_
  have hi : IntervalIntegrable (fun x : ℝ => (1/2)*x^(2*n+1)) volume 0 1 :=
    (integrable_pow (2*n+1)).const_mul _
  rw [integral_sub (integrable_pow (2*n)) hi,
    intervalIntegral.integral_const_mul, integral_unit_pow, integral_unit_pow]
  push_cast
  ring

theorem result : type_of% @OMA.S_arxiv_2012_05118.main := by
  intro n hn
  by_cases h : 2 ≤ n
  · simp only [h, iff_true]
    have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast h
    have hdiv : ((n : ℝ)+1)/(2*(n : ℝ)+1) ≤ 3/5 :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    have hR := mul_le_mul_of_nonneg_left (remainder_upper n) (by positivity : 0 ≤ (n : ℝ)+1)
    have hEq : ((n : ℝ)+1)*(1/(2*(n : ℝ)+1)-(1/2)/(2*(n : ℝ)+2)) =
        ((n : ℝ)+1)/(2*(n : ℝ)+1)-1/4 := by
      field_simp
      ring
    rw [hEq] at hR
    have hsplit : (harmonic (2*n) : ℝ)-(harmonic (n+1) : ℝ) =
        Real.log 2 - remainder n - 1/((n : ℝ)+1) := by
      rw [harmonic_step]
      linarith only [half_harmonic n]
    rw [hsplit]
    have hOne : ((n : ℝ)+1)*(1/((n : ℝ)+1)) = 1 := by field_simp
    calc
      _ < ((n : ℝ)+1)*Real.log 2 - 1 - 7/20 := by
        linarith only [Real.log_two_gt_d9]
      _ ≤ _ := by nlinarith only [hR, hdiv, hOne]
  · have he : n = 1 := by omega
    subst n
    norm_num

end OMA.X_arxiv_2012_05118

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_05118.main := OMA.X_arxiv_2012_05118.result
