import OMAStatements.S_mo_163709

open Filter MeasureTheory Set
open scoped Topology Real BigOperators

namespace OMA.P_mo_163709

open OMA.S_mo_163709

noncomputable section

def qexp (x : ℝ) : ℝ := Real.exp x - 1 - x
def phase (c x : ℝ) : ℝ := qexp x + qexp (-c*x)/c

lemma qexp_nonneg (x : ℝ) : 0 ≤ qexp x := by
  unfold qexp
  linarith [Real.add_one_le_exp x]

lemma qexp_quad {x : ℝ} (h : 0 ≤ x) : x^2/2 ≤ qexp x := by
  unfold qexp
  linarith [Real.quadratic_le_exp_of_nonneg h]

lemma phase_bound {c : ℝ} (hc : 0 < c) (x : ℝ) : min 1 c / 2 * x^2 ≤ phase c x := by
  by_cases hx : 0 ≤ x
  · have h := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) c) (sq_nonneg x)
    have hh := qexp_quad hx
    have hy : 0 ≤ qexp (-c*x)/c := div_nonneg (qexp_nonneg _) hc.le
    unfold phase
    linarith
  · have hh : c*x^2/2 ≤ qexp (-c*x)/c := by
      apply (le_div_iff₀ hc).2
      nlinarith [qexp_quad (show 0 ≤ -c*x by exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc.le) (le_of_not_ge hx))]
    have hm := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) c) (sq_nonneg x)
    unfold phase
    linarith [qexp_nonneg x]

lemma real_expErr (x : ℝ) : |qexp x - x^2/2| ≤ |x|^3 * Real.exp |x| := by
  have h : ‖Complex.exp (x : ℂ) - 1 - (x : ℂ) - (x : ℂ)^2/2‖ ≤
      ‖(x : ℂ)‖^3 * Real.exp ‖(x : ℂ)‖ := by
    convert Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 3 using 1
    congr 1
    norm_num [Finset.sum_range_succ]
    ring
  have he : ((qexp x - x^2/2 : ℝ) : ℂ) =
      Complex.exp (x : ℂ) - 1 - (x : ℂ) - (x : ℂ)^2/2 := by
    unfold qexp
    push_cast
    rfl
  rw [← he] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

lemma scaled_qexp {w : ℝ → ℝ} (hw : Tendsto w atTop atTop) (x : ℝ) :
    Tendsto (fun t => (w t)^2 * qexp (x / w t)) atTop (𝓝 (x^2/2)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero_norm' ?_ (hw.const_div_atTop (|x|^3 * Real.exp |x|))
  filter_upwards [hw.eventually_ge_atTop 1] with t ht
  have hp : 0 < w t := zero_lt_one.trans_le ht
  have he : (w t)^2 * qexp (x/w t) - x^2/2 =
      (w t)^2 * (qexp (x/w t) - (x/w t)^2/2) := by
    field_simp
  simp only [norm_norm]
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (real_expErr (x / w t)) (sq_nonneg _)).trans ?_
  rw [abs_div, abs_of_pos hp]
  have hd : |x| / w t ≤ |x| := div_le_self (abs_nonneg _) ht
  calc
    _ = (|x|^3 / w t) * Real.exp (|x| / w t) := by field_simp
    _ ≤ (|x|^3 / w t) * Real.exp |x| :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) (by positivity)
    _ = _ := by ring

lemma scaled_phase {w : ℝ → ℝ} (hw : Tendsto w atTop atTop) {c : ℝ} (_hc : 0 < c) (y : ℝ) :
    Tendsto (fun t => (w t)^2 * phase c (y / w t)) atTop (𝓝 ((1+c)/2*y^2)) := by
  have H := (scaled_qexp hw y).add ((scaled_qexp hw (-c*y)).div_const c)
  convert H using 1
  · funext t
    unfold phase
    rw [mul_div_assoc]
    ring
  · field_simp

def peak (c d w y : ℝ) : ℝ := Real.exp (d*y/w - w^2*phase c (y/w))

lemma peak_limit {c d : ℝ} (hc : 0 < c) {w : ℝ → ℝ} (hw : Tendsto w atTop atTop) (y : ℝ) :
    Tendsto (fun t => peak c d (w t) y) atTop (𝓝 (Real.exp (-((1+c)/2*y^2)))) := by
  have H := (hw.const_div_atTop (d*y)).sub (scaled_phase hw hc y)
  have H' := Real.continuous_exp.continuousAt.tendsto.comp H
  simpa [peak, Function.comp_def] using H'

lemma peak_bound {c d w : ℝ} (hc : 0 < c) (hw : 1 ≤ w) (y : ℝ) :
    ‖peak c d w y‖ ≤ Real.exp (d^2/min 1 c) * Real.exp (-(min 1 c/4)*y^2) := by
  have Hm : 0 < min 1 c := lt_min zero_lt_one hc
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hb : min 1 c/2*y^2 ≤ w^2*phase c (y/w) := by
    have h := mul_le_mul_of_nonneg_left (phase_bound hc (y/w)) (sq_nonneg w)
    calc
      _ = w^2*(min 1 c/2*(y/w)^2) := by field_simp
      _ ≤ _ := h
  have hb' : d*y/w ≤ |d| * |y| := by
    calc
      _ ≤ |d*y/w| := le_abs_self _
      _ = |d| * |y| / w := by rw [abs_div, abs_mul, abs_of_pos hw']
      _ ≤ _ := div_le_self (by positivity) hw
  have hy : |d| * |y| ≤ min 1 c/4*y^2 + d^2/min 1 c := by
    apply le_of_mul_le_mul_left _ Hm
    have He : min 1 c * (min 1 c/4*y^2 + d^2/min 1 c) =
        (min 1 c)^2/4*|y|^2 + |d|^2 := by
      rw [sq_abs, sq_abs]
      field_simp
    rw [He]
    nlinarith [sq_nonneg (min 1 c * |y| / 2 - |d|)]
  rw [peak, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma gaussian_limit {c d : ℝ} (hc : 0 < c) {w : ℝ → ℝ} (hw : Tendsto w atTop atTop) :
    Tendsto (fun t => ∫ y : ℝ, peak c d (w t) y) atTop (𝓝 (Real.sqrt (π / ((1+c)/2)))) := by
  rw [← integral_gaussian ((1+c)/2)]
  let B : ℝ → ℝ := fun y => Real.exp (d^2/min 1 c) * Real.exp (-(min 1 c/4)*y^2)
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t => (by fun_prop [peak, phase, qexp] : Continuous (peak c d (w t))).aestronglyMeasurable
  · filter_upwards [hw.eventually_ge_atTop 1] with t ht
    exact Eventually.of_forall (peak_bound hc ht)
  · exact (integrable_exp_neg_mul_sq (by positivity : 0 < min 1 c/4)).const_mul _
  · filter_upwards with y
    simpa only [neg_mul] using peak_limit (d := d) hc hw y


def exponent (c : ℝ) : ℝ := c/(c+1)
def power (c d : ℝ) : ℝ := -d/(c+1) - exponent c/2
def rate (A c : ℝ) : ℝ := A*(1+1/c)
def width (A c t : ℝ) : ℝ := Real.sqrt (A * t ^ exponent c)

lemma exponent_pos {c : ℝ} (hc : 0 < c) : 0 < exponent c := by unfold exponent; positivity

lemma width_tendsto {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    Tendsto (width A c) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp ((tendsto_rpow_atTop (exponent_pos hc)).const_mul_atTop hA)

lemma shift_exp {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (x : ℝ) :
    t * Real.exp (x - Real.log t/(c+1)) = t ^ exponent c * Real.exp x := by
  rw [Real.rpow_def_of_pos ht, ← Real.exp_add, ← Real.exp_log ht, ← Real.exp_add]
  congr 1
  simp only [Real.log_exp]
  unfold exponent
  field_simp; ring

lemma shift_reverse {c t : ℝ} (_hc : 0 < c) (ht : 0 < t) (x : ℝ) :
    Real.exp (-c*(x - Real.log t/(c+1))) = t ^ exponent c * Real.exp (-c*x) := by
  rw [Real.rpow_def_of_pos ht, ← Real.exp_add]
  congr 1
  unfold exponent
  ring

lemma phase_expansion {c : ℝ} (hc : 0 < c) (x : ℝ) :
    phase c x = Real.exp x + Real.exp (-c*x)/c - (1+1/c) := by
  unfold phase qexp
  field_simp; ring

lemma moment_factor {A c t : ℝ} (hA : 0 < A) (hc : 0 < c) (ht : 0 < t) (d : ℝ) :
    moment A c d t =
      t ^ power c d * Real.exp (-(rate A c) * t ^ exponent c) *
        ((Real.sqrt A)⁻¹ * ∫ y : ℝ, peak c d (width A c t) y) := by
  let w := width A c t
  let R := A*t ^ exponent c
  let J := fun x : ℝ => Real.exp (d*x - R*phase c x)
  have hR : 0 < R := by dsimp [R]; positivity
  have hw : 0 < w := Real.sqrt_pos.2 hR
  have hsq : w^2 = R := Real.sq_sqrt hR.le
  have hpoint (x : ℝ) : momentFn A c d t (x - Real.log t/(c+1)) =
      (t ^ (-d/(c+1)) * Real.exp (-(rate A c)*t^exponent c)) * J x := by
    unfold momentFn
    rw [shift_exp hc ht, shift_reverse hc ht, Real.rpow_def_of_pos ht (-d/(c+1))]
    dsimp [J, R, rate]
    rw [← Real.exp_add, ← Real.exp_add, phase_expansion hc]
    congr 1
    ring
  have hJ : (∫ y, peak c d w y) = w * ∫ x, J x := by
    have hh (y : ℝ) : peak c d w y = J (w⁻¹*y) := by
      unfold peak
      dsimp [J]
      rw [hsq, ← div_eq_inv_mul]
      congr 1
      ring
    simp_rw [hh, Measure.integral_comp_inv_mul_left, abs_of_pos hw, smul_eq_mul]
  have hinv : w⁻¹ = (Real.sqrt A)⁻¹ * t ^ (-(exponent c/2)) := by
    dsimp [w, width]
    rw [Real.sqrt_mul hA.le, mul_inv, Real.sqrt_eq_rpow (t ^ exponent c), ← Real.rpow_mul ht.le,
      ← Real.rpow_neg ht.le, show exponent c * (1/2) = exponent c / 2 by ring]
  have hshift : (∫ x, momentFn A c d t (x - Real.log t/(c+1))) = moment A c d t := by
    simpa only [sub_eq_add_neg, moment] using
      integral_add_right_eq_self (μ := volume) (momentFn A c d t) (-(Real.log t/(c+1)))
  rw [← hshift]
  simp_rw [hpoint]
  rw [integral_const_mul]
  change _ = t ^ power c d * Real.exp (-(rate A c) * t ^ exponent c) *
    ((Real.sqrt A)⁻¹ * ∫ y, peak c d w y)
  have hdivide : (∫ x, J x) = w⁻¹ * ∫ y, peak c d w y := by
    rw [hJ, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
  rw [hdivide, hinv, power, sub_eq_add_neg, Real.rpow_add ht]
  ring

lemma ratio_limit {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (d : ℝ) :
    Tendsto (fun t : ℝ => moment A c d t /
      (t ^ power c d * Real.exp (-(rate A c) * t ^ exponent c))) atTop
      (𝓝 ((Real.sqrt A)⁻¹ * Real.sqrt (π / ((1+c)/2)))) := by
  have h := (gaussian_limit (d := d) hc (width_tendsto hA hc)).const_mul (Real.sqrt A)⁻¹
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [moment_factor hA hc ht]
  have hp : 0 < t ^ power c d * Real.exp (-(rate A c) * t ^ exponent c) := by positivity
  field_simp





lemma integrable_weight {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (d : ℝ) :
    Integrable (momentFn A c d 1) := by
  let b := A * min 1 c
  have hb : 0 < b := by dsimp [b]; exact mul_pos hA (lt_min zero_lt_one hc)
  apply ((integrable_exp_neg_mul_sq (by positivity : 0 < b/4)).const_mul (Real.exp (d^2/b))).mono'
  · exact (by unfold momentFn; fun_prop : Continuous (momentFn A c d 1)).aestronglyMeasurable
  · filter_upwards with x
    rw [momentFn, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have he : b/2*x^2 ≤ A*phase c x := by
      have H := mul_le_mul_of_nonneg_left (phase_bound hc x) hA.le
      dsimp [b]
      linarith
    have hx : d*x ≤ b/4*x^2+d^2/b := by
      apply le_of_mul_le_mul_left _ hb
      have hi : b*(b/4*x^2+d^2/b) = b^2/4*x^2+d^2 := by field_simp
      rw [hi]
      nlinarith [sq_nonneg (b*x/2-d)]
    rw [phase_expansion hc] at he
    have hp : 0 ≤ A*(1+1/c) := by positivity
    nlinarith

lemma geometric_moment_pointwise (μ A c d z x : ℝ) (n : ℕ) :
    momentFn A c d 1 x * (μ*z) * (μ*z*kernel A x)^n =
      (μ^(n+1)*z^(n+1)) * momentFn A c d (n+1 : ℕ) x := by
  have hpow : (μ*z*kernel A x)^n =
      (μ^n*z^n) * Real.exp ((n : ℝ)*(-A*Real.exp x)) := by
    rw [kernel, mul_pow, mul_pow, Real.exp_nat_mul]
  rw [hpow, pow_succ μ, pow_succ z]
  have he : momentFn A c d 1 x * Real.exp ((n : ℝ)*(-A*Real.exp x)) =
      momentFn A c d (n+1 : ℕ) x := by
    unfold momentFn
    rw [← Real.exp_add, Nat.cast_succ]
    congr 1
    ring
  rw [← he]
  ring

lemma integrated_term (μ A c d z : ℝ) (n : ℕ) :
    (∫ x, momentFn A c d 1 x * (μ*z) * (μ*z*kernel A x)^n) =
      coeff μ A c d (n+1) * z^(n+1) := by
  simp_rw [geometric_moment_pointwise]
  rw [integral_const_mul, coeff, if_neg (Nat.succ_ne_zero n), moment]
  ring

set_option maxHeartbeats 450000 in
lemma series_model {μ A c d z : ℝ} (hA : 0 < A) (hc : 0 < c) (hz : |μ*z| < 1) :
    HasSum (fun n : ℕ => coeff μ A c d n * z^n) (generating μ A c d z) := by
  let W := momentFn A c d 1
  let q := μ*z
  let f (n : ℕ) (x : ℝ) := W x*q*(q*kernel A x)^n
  have hW : Integrable W := integrable_weight hA hc d
  have hW0 (x : ℝ) : 0 ≤ W x := Real.exp_nonneg _
  have hK (x : ℝ) : |kernel A x| ≤ 1 := by
    rw [kernel, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA.le) (Real.exp_nonneg _)
  have hfCont (n : ℕ) : Continuous (f n) := by dsimp [f, W, momentFn, kernel]; fun_prop
  have hfn (n : ℕ) (x : ℝ) : ‖f n x‖ ≤ (|q| * |q|^n) * W x := by
    rw [Real.norm_eq_abs]
    simp only [f, abs_mul, abs_pow, abs_of_nonneg (hW0 x)]
    have hp : (|q| * |kernel A x|)^n ≤ |q|^n := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left (hK x) (abs_nonneg q)]
    calc
      _ ≤ W x * |q| * |q|^n := mul_le_mul_of_nonneg_left hp (mul_nonneg (hW0 _) (abs_nonneg _))
      _ = _ := by ring
  have hInt (n : ℕ) : Integrable (f n) :=
    (hW.const_mul _).mono' (hfCont n).aestronglyMeasurable (Eventually.of_forall (hfn n))
  have hgeo := hasSum_geometric_of_abs_lt_one (r := |q|) (by rw [abs_abs]; exact hz)
  have hpos (n : ℕ) : 0 ≤ ‖∫ x, f n x‖ := norm_nonneg _
  have hdom (n : ℕ) : ‖∫ x, f n x‖ ≤ |q|^n * (|q| * ∫ x, W x) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ x, (|q| * |q|^n) * W x :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hW.const_mul _)
          (Eventually.of_forall (hfn n))
      _ = _ := by rw [integral_const_mul]; ring
  have hSumm := Summable.of_nonneg_of_le hpos hdom
    (hgeo.summable.mul_right (|q| * ∫ x, W x))
  have hsum : HasSum (fun n : ℕ => ∫ x, f n x) (generating μ A c d z) := by
    apply (hasSum_iff_tendsto_nat_of_summable_norm hSumm).2
    let B : ℝ → ℝ := fun x => (|q| * (1 - |q|)⁻¹) * W x
    have hD : Tendsto (fun n : ℕ => ∫ x, ∑ j ∈ Finset.range n, f j x) atTop
        (𝓝 (generating μ A c d z)) := by
      unfold generating
      refine tendsto_integral_of_dominated_convergence B ?_ (hW.const_mul _) ?_ ?_
      · intro n
        exact (continuous_finsetSum _ fun j _ => hfCont j).aestronglyMeasurable
      · intro n
        filter_upwards with x
        have hs : ∑ j ∈ Finset.range n, |q|^j ≤ (1 - |q|)⁻¹ := by
          rw [← hgeo.tsum_eq]
          exact hgeo.summable.sum_le_tsum _ (fun j _ => pow_nonneg (abs_nonneg q) j)
        calc
          _ ≤ ∑ j ∈ Finset.range n, ‖f j x‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range n, (|q| * |q|^j) * W x := Finset.sum_le_sum fun j _ => hfn j x
          _ = (|q| * ∑ j ∈ Finset.range n, |q|^j) * W x := by
            rw [Finset.mul_sum, Finset.sum_mul]
          _ ≤ B x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (abs_nonneg q)) (hW0 x)
      · filter_upwards with x
        have hp : |q * kernel A x| < 1 := calc
          _ = |q| * |kernel A x| := abs_mul _ _
          _ ≤ |q| := mul_le_of_le_one_right (abs_nonneg q) (hK x)
          _ < 1 := hz
        have HH := ((hasSum_geometric_of_abs_lt_one hp).mul_left (W x*q)).tendsto_sum_nat
        simpa [f, W, q, div_eq_mul_inv] using HH
    apply hD.congr
    intro n
    exact integral_finsetSum _ (fun j _ => hInt j)
  have hshift : HasSum (fun n : ℕ => coeff μ A c d (n+1) * z^(n+1)) (generating μ A c d z) := by
    have heq : (fun n : ℕ => ∫ x, f n x) = fun n : ℕ => coeff μ A c d (n+1) * z^(n+1) :=
      funext (integrated_term μ A c d z)
    rw [heq] at hsum
    exact hsum
  have ht := (hasSum_nat_add_iff (f := fun n => coeff μ A c d n * z^n) 1).mp hshift
  rw [Finset.sum_range_one, show coeff μ A c d 0 = 0 by simp [coeff], zero_mul, add_zero] at ht
  exact ht

lemma coeff_pos {μ A c : ℝ} (hμ : 0 < μ) (hA : 0 < A) (hc : 0 < c) (d : ℝ) {n : ℕ} (hn : 0 < n) :
    0 < coeff μ A c d n := by
  rw [coeff, if_neg hn.ne']
  apply mul_pos (pow_pos hμ _)
  have hC : Continuous (momentFn A c d (n : ℝ)) := by unfold momentFn; fun_prop
  have hI : Integrable (momentFn A c d (n : ℝ)) := by
    apply (integrable_weight hA hc d).mono' hC.aestronglyMeasurable
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    filter_upwards with x
    unfold momentFn
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_right hn' (Real.exp_nonneg x)
    nlinarith [mul_le_mul_of_nonneg_left H hA.le]
  exact integral_exp_pos hI

lemma coeff_limit {μ A c : ℝ} (hμ : 0 < μ) (hA : 0 < A) (hc : 0 < c) (d : ℝ) :
    Tendsto (fun n : ℕ => coeff μ A c d n /
        (μ^n * ((n : ℝ)^power c d * Real.exp (-(rate A c) * (n : ℝ)^exponent c)))) atTop
      (𝓝 ((Real.sqrt A)⁻¹ * Real.sqrt (π / ((1+c)/2)))) := by
  have H := (ratio_limit hA hc d).comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Function.comp_apply, coeff, if_neg hn.ne']
  exact (mul_div_mul_left _ _ (pow_pos hμ n).ne').symm

lemma answer {μ a σ : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hσ : 0 < σ) (hσ' : σ < 1) (g : ℝ) :
    let c := σ/(1-σ)
    let A := a*σ
    let d := -(c+1)*(g+σ/2)
    (∀ z : ℝ, |μ*z| < 1 → HasSum (fun n : ℕ => coeff μ A c d n * z^n) (generating μ A c d z)) ∧
    (∀ n : ℕ, 0 < n → 0 < coeff μ A c d n) ∧
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun n : ℕ => coeff μ A c d n /
      (μ^n * ((n : ℝ)^g * Real.exp (-a*(n : ℝ)^σ)))) atTop (𝓝 C) := by
  intro c A d
  have hc : 0 < c := div_pos hσ (sub_pos.mpr hσ')
  have hA : 0 < A := mul_pos ha hσ
  have hsc : exponent c = σ := by
    have hd : 1 - σ ≠ 0 := (sub_pos.mpr hσ').ne'
    have hden : c+1 = (1-σ)⁻¹ := by dsimp [c]; field_simp; ring
    rw [exponent, hden, div_inv_eq_mul]
    dsimp [c]
    field_simp
  have hp : power c d = g := by
    unfold power
    rw [hsc]
    dsimp [d]
    field_simp
    ring
  have hr : rate A c = a := by
    dsimp [rate, A, c]
    field_simp
    ring
  refine ⟨fun z hz => series_model hA hc hz, fun n hn => coeff_pos hμ hA hc d hn,
    (Real.sqrt A)⁻¹ * Real.sqrt (π / ((1+c)/2)), by positivity, ?_⟩
  simpa only [hsc, hp, hr] using coeff_limit hμ hA hc d

lemma answer_base {μ ρ σ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hσ : 0 < σ) (hσ' : σ < 1) (g : ℝ) :
    let c := σ/(1-σ)
    let A := (-Real.log ρ)*σ
    let d := -(c+1)*(g+σ/2)
    (∀ z : ℝ, |μ*z| < 1 → HasSum (fun n : ℕ => coeff μ A c d n * z^n) (generating μ A c d z)) ∧
    (∀ n : ℕ, 0 < n → 0 < coeff μ A c d n) ∧
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun n : ℕ => coeff μ A c d n /
      (μ^n * ((n : ℝ)^g * ρ^((n : ℝ)^σ)))) atTop (𝓝 C) := by
  have ha : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ')
  simpa only [Real.rpow_def_of_pos hρ, neg_neg] using answer hμ ha hσ hσ' g

end
end OMA.P_mo_163709

theorem OMA.solution : type_of% @OMA.S_mo_163709.main := by
  intro μ ρ σ hμ hρ hρ' hσ hσ' g
  exact OMA.P_mo_163709.answer_base hμ hρ hρ' hσ hσ' g
