import OMAStatements.S_mo_183058
import Mathlib

open MeasureTheory

theorem moment_lower (w : ℝ → ℝ) (c : ℝ)
    (hc : 0 < c)
    (hl : ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ w x)
    (hw : IntervalIntegrable w volume (0 : ℝ) 1)
    (k : ℕ) : c / (k + 1 : ℝ) ≤ OMA.S_mo_183058.moment w k := by
  have hi : IntervalIntegrable (fun x : ℝ => x ^ k * w x) volume 0 1 := by
    exact hw.continuousOn_mul (continuous_id.pow k).continuousOn
  have hj : IntervalIntegrable (fun x : ℝ => x ^ k * c) volume 0 1 :=
    ((continuous_id.pow k).mul continuous_const).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on
    (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := volume)
    (f := fun x : ℝ => x ^ k * c)
    (g := fun x : ℝ => x ^ k * w x)
    (by norm_num) hj hi
    (fun x hx => mul_le_mul_of_nonneg_left (hl x hx) (pow_nonneg hx.1 _))
  have hpow : (∫ x in (0 : ℝ)..1, x ^ k) = (1 : ℝ)/(k + 1 : ℝ) := by
    rw [integral_pow]
    simp
  unfold OMA.S_mo_183058.moment
  rw [intervalIntegral.integral_mul_const, hpow] at hm
  convert hm using 1 <;> ring

theorem moment_diff_eq (w : ℝ → ℝ)
    (hw : IntervalIntegrable w volume (0 : ℝ) 1) (k : ℕ) :
    OMA.S_mo_183058.moment w (2*k) - 2 * OMA.S_mo_183058.moment w (2*k+1) + OMA.S_mo_183058.moment w (2*k+2) =
      ∫ x in (0 : ℝ)..1, x^(2*k)*(1-x)^2*w x := by
  have hi (j : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ j * w x) volume 0 1 :=
    hw.continuousOn_mul (continuous_id.pow j).continuousOn
  have hfun (x : ℝ) :
      x ^ (2*k)*w x - 2*(x^(2*k+1)*w x) + x^(2*k+2)*w x =
        x^(2*k)*(1-x)^2*w x := by
    rw [show 2*k+2 = 2*k+2 by omega]
    rw [pow_add x (2*k) 1, pow_add x (2*k) 2]
    ring
  calc
    _ = ∫ x in (0 : ℝ)..1,
      x ^ (2*k)*w x - 2*(x^(2*k+1)*w x) + x^(2*k+2)*w x := by
        rw [intervalIntegral.integral_add ((hi (2*k)).sub ((hi (2*k+1)).const_mul 2)) (hi (2*k+2)),
          intervalIntegral.integral_sub (hi (2*k)) ((hi (2*k+1)).const_mul 2),
          intervalIntegral.integral_const_mul]
        rfl
    _ = ∫ x in (0 : ℝ)..1, x^(2*k)*(1-x)^2*w x := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact hfun x

theorem polynomial_integral (k : ℕ) :
    (∫ x in (0 : ℝ)..1, x^(2*k)*(1-x)^2) =
      1 / ((2*k+1 : ℕ) : ℝ) - 2 / ((2*k+2 : ℕ) : ℝ) +
        1 / ((2*k+3 : ℕ) : ℝ) := by
  have hi (j : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ j) volume 0 1 :=
    (continuous_id.pow j).intervalIntegrable _ _
  have hfun (x : ℝ) :
      x^(2*k)*(1-x)^2 = x^(2*k)-2*x^(2*k+1)+x^(2*k+2) := by
    rw [pow_add x (2*k) 1, pow_add x (2*k) 2]
    ring
  calc
    _ = ∫ x in (0 : ℝ)..1,
      x^(2*k)-2*x^(2*k+1)+x^(2*k+2) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact hfun x
    _ = (∫ x in (0 : ℝ)..1, x^(2*k)) -
        2*(∫ x in (0 : ℝ)..1, x^(2*k+1)) +
          (∫ x in (0 : ℝ)..1, x^(2*k+2)) := by
        rw [intervalIntegral.integral_add ((hi (2*k)).sub ((hi (2*k+1)).const_mul 2)) (hi (2*k+2)),
          intervalIntegral.integral_sub (hi (2*k)) ((hi (2*k+1)).const_mul 2),
          intervalIntegral.integral_const_mul]
    _ = _ := by
        rw [integral_pow, integral_pow, integral_pow]
        simp
        ring

theorem moment_diff_upper (w : ℝ → ℝ) (C : ℝ)
    (hu : ∀ x ∈ Set.Icc (0 : ℝ) 1, w x ≤ C)
    (hw : IntervalIntegrable w volume (0 : ℝ) 1) (k : ℕ) :
    OMA.S_mo_183058.moment w (2*k) - 2*OMA.S_mo_183058.moment w (2*k+1) + OMA.S_mo_183058.moment w (2*k+2) ≤
      C * (1 / ((2*k+1 : ℕ) : ℝ) - 2 / ((2*k+2 : ℕ) : ℝ) +
        1 / ((2*k+3 : ℕ) : ℝ)) := by
  have hP : Continuous (fun x : ℝ => x^(2*k)*(1-x)^2) := by fun_prop
  have hleft : IntervalIntegrable (fun x : ℝ => x^(2*k)*(1-x)^2*w x) volume 0 1 := by
    simpa [mul_comm] using hw.continuousOn_mul hP.continuousOn
  have hright : IntervalIntegrable (fun x : ℝ => x^(2*k)*(1-x)^2*C) volume 0 1 :=
    (hP.mul continuous_const).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := (1 : ℝ))
    (μ := volume) (f := fun x : ℝ => x^(2*k)*(1-x)^2*w x)
    (g := fun x : ℝ => x^(2*k)*(1-x)^2*C)
    (by norm_num) hleft hright (by
      intro x hx
      exact mul_le_mul_of_nonneg_left (hu x hx)
        (mul_nonneg (pow_nonneg hx.1 _) (sq_nonneg _)))
  rw [← moment_diff_eq w hw k] at hm
  rw [intervalIntegral.integral_mul_const, polynomial_integral k] at hm
  nlinarith

theorem rational_eval (k : ℕ) :
    1 / ((2*k+1 : ℕ) : ℝ) - 2 / ((2*k+2 : ℕ) : ℝ) +
      1 / ((2*k+3 : ℕ) : ℝ) =
    2 / (((2*k+1 : ℕ) : ℝ) * ((2*k+2 : ℕ) : ℝ) * ((2*k+3 : ℕ) : ℝ)) := by
  have h1 : ((2*k+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((2*k+2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : ((2*k+3 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem moment_diff_nonneg (w : ℝ → ℝ) (c : ℝ)
    (hc : 0 < c) (hl : ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ w x)
    (hw : IntervalIntegrable w volume (0 : ℝ) 1) (k : ℕ) :
    0 ≤ OMA.S_mo_183058.moment w (2*k) - 2*OMA.S_mo_183058.moment w (2*k+1) + OMA.S_mo_183058.moment w (2*k+2) := by
  rw [moment_diff_eq w hw k]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  have hxw : 0 ≤ w x := le_trans hc.le (hl x hx)
  exact mul_nonneg (mul_nonneg (pow_nonneg hx.1 _) (sq_nonneg _)) hxw

theorem ratio_bound (w : ℝ → ℝ) (c C : ℝ)
    (hc : 0 < c)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ w x ∧ w x ≤ C)
    (hw : IntervalIntegrable w volume (0 : ℝ) 1) (k : ℕ) :
    0 ≤ (OMA.S_mo_183058.moment w (2*k) - 2*OMA.S_mo_183058.moment w (2*k+1) + OMA.S_mo_183058.moment w (2*k+2)) / OMA.S_mo_183058.moment w (2*k+1) ∧
    (OMA.S_mo_183058.moment w (2*k) - 2*OMA.S_mo_183058.moment w (2*k+1) + OMA.S_mo_183058.moment w (2*k+2)) / OMA.S_mo_183058.moment w (2*k+1) ≤
      (2*C/c) / ((k:ℝ)+1)^2 := by
  let a : ℝ := ((2*k+1 : ℕ) : ℝ)
  let b : ℝ := ((2*k+2 : ℕ) : ℝ)
  let d : ℝ := ((2*k+3 : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hC : 0 < C := lt_of_lt_of_le hc ((hb 0 (by norm_num)).1.trans (hb 0 (by norm_num)).2)
  have hdenlower : c / b ≤ OMA.S_mo_183058.moment w (2*k+1) := by
    convert moment_lower w c hc (fun x hx => (hb x hx).1) hw (2*k+1) using 1
    dsimp [b]
    push_cast
    ring
  have hden : 0 < OMA.S_mo_183058.moment w (2*k+1) :=
    lt_of_lt_of_le (div_pos hc hbpos) hdenlower
  have hnumlow := moment_diff_nonneg w c hc (fun x hx => (hb x hx).1) hw k
  have hnumhigh := moment_diff_upper w C (fun x hx => (hb x hx).2) hw k
  rw [rational_eval k] at hnumhigh
  have hnumhigh' :
      OMA.S_mo_183058.moment w (2*k) - 2*OMA.S_mo_183058.moment w (2*k+1) + OMA.S_mo_183058.moment w (2*k+2) ≤ C*2/(a*b*d) := by
    simpa only [a, b, d, div_eq_mul_inv, mul_assoc] using hnumhigh
  constructor
  · exact div_nonneg hnumlow hden.le
  · have hrat :
        (OMA.S_mo_183058.moment w (2*k) - 2*OMA.S_mo_183058.moment w (2*k+1) + OMA.S_mo_183058.moment w (2*k+2)) / OMA.S_mo_183058.moment w (2*k+1) ≤
        (2*C/c)/(a*d) := by
      calc
        _ ≤ (C*2/(a*b*d)) / OMA.S_mo_183058.moment w (2*k+1) :=
          div_le_div_of_nonneg_right hnumhigh' hden.le
        _ ≤ (C*2/(a*b*d)) / (c/b) :=
          div_le_div_of_nonneg_left (by positivity) (div_pos hc hbpos) hdenlower
        _ = (2*C/c)/(a*d) := by
          field_simp
    have hprod : ((k:ℝ)+1)^2 ≤ a*d := by
      dsimp [a, d]
      push_cast
      nlinarith [sq_nonneg (k:ℝ)]
    exact hrat.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod)

theorem moment_sufficiency (w : ℝ → ℝ) (c C : ℝ)
    (hc : 0 < c)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ w x ∧ w x ≤ C)
    (hw : IntervalIntegrable w volume (0 : ℝ) 1) :
    Summable (fun k : ℕ =>
      (OMA.S_mo_183058.moment w (2*k) - 2*OMA.S_mo_183058.moment w (2*k+1) + OMA.S_mo_183058.moment w (2*k+2)) / OMA.S_mo_183058.moment w (2*k+1)) := by
  have hs : Summable (fun k : ℕ => 1 / (((k:ℝ)+1)^2)) := by
    have hp := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    apply hp.congr
    intro k
    have hk : 0 ≤ (k : ℝ) + 1 := by positivity
    simp [abs_of_nonneg hk, Real.rpow_natCast]
  have hbound : Summable (fun k : ℕ => (2*C/c) / (((k:ℝ)+1)^2)) := by
    simpa [div_eq_mul_inv] using hs.mul_left (2*C/c)
  exact Summable.of_nonneg_of_le
    (fun k => (ratio_bound w c C hc hb hw k).1)
    (fun k => (ratio_bound w c C hc hb hw k).2) hbound


theorem OMA.solution : type_of% @OMA.S_mo_183058.main := by
  intro w c C hc hb hw _
  exact moment_sufficiency w c C hc hb hw
