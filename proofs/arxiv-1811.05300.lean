import OMAStatements.S_arxiv_1811_05300

namespace OMA.HeatKernel181105300

open OMA.S_arxiv_1811_05300

theorem frequency_lower_bound (n : ℕ) : (n : ℝ) + 1 ≤ frequency n := by
  simp only [frequency, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hpi : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  calc
    (n : ℝ) + 1 ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    _ ≤ (2 * (n : ℝ) + 1) * (Real.pi / 2) :=
      le_mul_of_one_le_right (by positivity) hpi

theorem frequency_upper_bound (n : ℕ) : frequency n ≤ ((n : ℝ) + 1) * Real.pi := by
  simp only [frequency, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  nlinarith [Real.pi_pos]

theorem frequency_one_le (n : ℕ) : 1 ≤ frequency n :=
  (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans (frequency_lower_bound n)

theorem heat_weight_nonneg (δ t : ℝ) (n : ℕ) : 0 ≤ heatWeight δ t n := by
  unfold heatWeight
  positivity

theorem summable_weighted_frequency {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    Summable (fun n => heatWeight δ t n * frequency n) := by
  have htime := mul_pos ht hδ
  have hexp : Summable (fun n : ℕ => Real.exp (-(t * δ) * (n : ℝ))) := by
    simpa only [pow_zero, one_mul] using Real.summable_pow_mul_exp_neg_nat_mul 0 htime
  have hlinear : Summable (fun n : ℕ => (n : ℝ) * Real.exp (-(t * δ) * (n : ℝ))) := by
    simpa only [pow_one] using Real.summable_pow_mul_exp_neg_nat_mul 1 htime
  refine ((hlinear.add hexp).mul_left (Real.pi / 2)).of_nonneg_of_le
    (fun n => mul_nonneg (heat_weight_nonneg δ t n) (zero_le_one.trans (frequency_one_le n))) ?_
  intro n
  have hsq : (n : ℝ) ≤ frequency n ^ 2 := calc
    (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    _ ≤ frequency n := frequency_lower_bound n
    _ ≤ frequency n ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right (zero_le_one.trans (frequency_one_le n)) (frequency_one_le n)
  have hdecay : Real.exp (-(t * δ) * frequency n ^ 2) ≤ Real.exp (-(t * δ) * (n : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr htime.le))
  calc
    heatWeight δ t n * frequency n
        ≤ (Real.exp (-(t * δ) * (n : ℝ)) / 2) * (((n : ℝ) + 1) * Real.pi) :=
      mul_le_mul (div_le_div_of_nonneg_right hdecay (by norm_num)) (frequency_upper_bound n)
        (zero_le_one.trans (frequency_one_le n)) (by positivity)
    _ = _ := by ring

theorem summable_heat_weight {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    Summable (heatWeight δ t) :=
  (summable_weighted_frequency hδ ht).of_nonneg_of_le (heat_weight_nonneg δ t)
    (fun n => le_mul_of_one_le_right (heat_weight_nonneg δ t n) (frequency_one_le n))

theorem norm_mul_mul_le {a b c : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    ‖a * b * c‖ ≤ a := by
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
  calc
    a * |b| * |c| ≤ (a * 1) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb ha) hc (abs_nonneg _) (by simpa using ha)
    _ = a := by simp

theorem kernel_first_derivative {trig slope : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt trig (slope z) z)
    (hb : ∀ z, |trig z| ≤ 1) (hs : ∀ z, |slope z| ≤ 1)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (x y : ℝ) :
    deriv (fun z => kernel trig δ t z y) x =
      ∑' n, heatWeight δ t n * frequency n * slope (frequency n * x) * trig (frequency n * y) := by
  unfold kernel
  refine (hasDerivAt_tsum
    (g := fun n z => heatWeight δ t n * trig (frequency n * z) * trig (frequency n * y))
    (g' := fun n z =>
      heatWeight δ t n * frequency n * slope (frequency n * z) * trig (frequency n * y))
    (y₀ := x) (summable_weighted_frequency hδ ht) ?_ ?_ ?_ x).deriv
  · intro n z
    have hscale : HasDerivAt (fun u : ℝ => frequency n * u) (frequency n) z :=
      hasDerivAt_const_mul (frequency n)
    have hcompose := (hd (frequency n * z)).comp z hscale
    simpa only [Function.comp_apply, mul_comm (slope (frequency n * z)) (frequency n),
      ← mul_assoc] using
      ((hcompose.const_mul (heatWeight δ t n)).mul_const (trig (frequency n * y)))
  · intro n z
    exact norm_mul_mul_le
      (mul_nonneg (heat_weight_nonneg δ t n) (zero_le_one.trans (frequency_one_le n)))
      (hs _) (hb _)
  · exact (summable_heat_weight hδ ht).of_norm_bounded fun n =>
      norm_mul_mul_le (heat_weight_nonneg δ t n) (hb _) (hb _)

theorem heat_kernel_symm (trig : ℝ → ℝ) (δ t x y : ℝ) :
    kernel trig δ t x y = kernel trig δ t y x := by
  unfold kernel
  exact tsum_congr fun n => mul_right_comm _ _ _

theorem kernel_second_derivative {trig slope : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt trig (slope z) z)
    (hb : ∀ z, |trig z| ≤ 1) (hs : ∀ z, |slope z| ≤ 1)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (x y : ℝ) :
    deriv (fun z => kernel trig δ t x z) y =
      ∑' n, heatWeight δ t n * frequency n * slope (frequency n * y) * trig (frequency n * x) := by
  rw [show (fun z => kernel trig δ t x z) = (fun z => kernel trig δ t z x) from
    funext (heat_kernel_symm trig δ t x)]
  exact kernel_first_derivative hd hb hs hδ ht y x

end OMA.HeatKernel181105300

open OMA.HeatKernel181105300

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05300.main := by
  intro δ t x y hδ ht _ _
  have hnegSin : ∀ z, |-(Real.sin z)| ≤ 1 := by
    intro z
    simpa only [abs_neg] using Real.abs_sin_le_one z
  constructor
  · rw [kernel_first_derivative Real.hasDerivAt_sin Real.abs_sin_le_one Real.abs_cos_le_one
          hδ ht x y,
        kernel_second_derivative Real.hasDerivAt_cos Real.abs_cos_le_one hnegSin hδ ht x y,
        ← tsum_neg]
    exact tsum_congr fun n => by ring
  · rw [kernel_first_derivative Real.hasDerivAt_cos Real.abs_cos_le_one hnegSin hδ ht x y,
        kernel_second_derivative Real.hasDerivAt_sin Real.abs_sin_le_one Real.abs_cos_le_one
          hδ ht x y,
        ← tsum_neg]
    exact tsum_congr fun n => by ring
