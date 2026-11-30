import OMAReductions.R_mo_360993_R1

section
namespace Mo360993Small

def P (w v : ℝ) := (4430+v*(4750+v*(3000+v*(-1250)))) + w*(18540+v*(13500+v*(-4500))) + w^2*(23040) + w^3*(7680)
def Q (w v : ℝ) := (-1155+v*(-1395+v*(-975+v*(-1750+v*(625))))) + w*(-6740+v*(-7860+v*(-6200+v*(4500)))) + w^2*(-12640+v*(-8160+v*(10400))) + w^3*(-7680+v*(7680))

def seriesNum (v : ℝ) :=
  210*(v-1)*(v+1)^6 + 70*(v-1)^3*(v+1)^4 +
  42*(v-1)^5*(v+1)^2 + 30*(v-1)^7

def lowNum (w v : ℝ) := 105*(v+1)^7 * P w v + seriesNum v * Q w v
def highNum (w v : ℝ) := 2*v*lowNum w v + 105*(v-1)^9 * Q w v

set_option maxHeartbeats 2400000 in
theorem lowNum_nonneg (w v : ℝ) (hw : 0 ≤ w) (hv : 1 ≤ v) : 0 ≤ lowNum w v := by
  by_cases h₃ : v < 3
  · let t := (v-1)/(3-v)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have he : v = (1+3*t)/(1+t) := by
      apply (eq_div_iff (by positivity : (1+t : ℝ) ≠ 0)).2
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr h₃)]
      <;> ring
    rw [he]
    unfold lowNum P Q seriesNum
    field_simp
    ring_nf
    positivity
  by_cases h₄ : v < 4
  · let t := (v-3)/(4-v)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have he : v = (3+4*t)/(1+t) := by
      apply (eq_div_iff (by positivity : (1+t : ℝ) ≠ 0)).2
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr h₄)]
      <;> ring
    rw [he]
    unfold lowNum P Q seriesNum
    field_simp
    ring_nf
    positivity
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le (le_of_not_gt h₄)
  unfold lowNum P Q seriesNum
  ring_nf
  positivity

set_option maxHeartbeats 2400000 in
theorem highNum_nonneg (w v : ℝ) (hw : 0 ≤ w) (hv : 1 ≤ v) : 0 ≤ highNum w v := by
  by_cases h₃ : v < 3
  · let t := (v-1)/(3-v)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have he : v = (1+3*t)/(1+t) := by
      apply (eq_div_iff (by positivity : (1+t : ℝ) ≠ 0)).2
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr h₃)]
      <;> ring
    rw [he]
    unfold highNum lowNum P Q seriesNum
    field_simp
    ring_nf
    positivity
  by_cases h₄ : v < 4
  · let t := (v-3)/(4-v)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have he : v = (3+4*t)/(1+t) := by
      apply (eq_div_iff (by positivity : (1+t : ℝ) ≠ 0)).2
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr h₄)]
      <;> ring
    rw [he]
    unfold highNum lowNum P Q seriesNum
    field_simp
    ring_nf
    positivity
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le (le_of_not_gt h₄)
  unfold highNum lowNum P Q seriesNum
  ring_nf
  positivity

set_option maxHeartbeats 2400000 in
theorem log_polynomial_nonneg (w v : ℝ) (hw : 0 ≤ w) (hv : 0 < v) : 0 ≤ P w v + Q w v * Real.log v := by
  by_cases hv₁ : v < 1
  · have hl := Real.log_nonpos hv.le hv₁.le
    let t := (1-v)/v
    have ht : 0 ≤ t := div_nonneg (by linarith) hv.le
    have he : v = 1/(1+t) := by dsimp [t]; field_simp; ring
    have hp : 0 ≤ P w v := by
      rw [he]; unfold P; field_simp; ring_nf; positivity
    have hq : Q w v ≤ 0 := by
      rw [← neg_nonneg, he]; unfold Q; field_simp; ring_nf; positivity
    exact add_nonneg hp (mul_nonneg_of_nonpos_of_nonpos hq hl)
  have hv₁ : 1 ≤ v := le_of_not_gt hv₁
  let z := (v-1)/(v+1)
  have hz : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz' : z < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have he : (1+z)/(1-z) = v := by
    dsimp [z]
    field_simp
    ring
  have lo := Real.sum_range_le_log_div hz hz' 4
  have hi := Real.log_div_le_sum_range_add hz hz' 4
  rw [he] at lo hi
  norm_num [Finset.sum_range_succ] at lo hi
  have denom : 0 < 105*(v+1)^7 := by positivity
  have hd : 0 < 1-z^2 := by nlinarith
  have heq : seriesNum v / (105*(v+1)^7) = 2*(z + z^3/3 + z^5/5 + z^7/7) := by
    unfold seriesNum z
    field_simp
    ring
  have er : 2 * z^9 / (1-z^2) = (v-1)^9/(2*v*(v+1)^7) := by
    apply (div_eq_div_iff (ne_of_gt hd) (by positivity)).2
    dsimp [z]
    field_simp [hv.ne']
    <;> ring
  by_cases hq : 0 ≤ Q w v
  · have hl : seriesNum v / (105*(v+1)^7) ≤ Real.log v := by rw [heq]; linarith
    have h := lowNum_nonneg w v hw hv₁
    unfold lowNum at h
    have hp : 0 ≤ P w v + Q w v * (seriesNum v / (105*(v+1)^7)) := by
      field_simp
      linarith
    nlinarith only [hp, mul_nonneg hq (sub_nonneg.mpr hl)]
  · have hu : Real.log v ≤ seriesNum v / (105*(v+1)^7) + (v-1)^9/(2*v*(v+1)^7) := by
      rw [heq, ← er, mul_div_assoc]
      linarith
    have h := highNum_nonneg w v hw hv₁
    unfold highNum lowNum at h
    have hp : 0 ≤ P w v + Q w v * (seriesNum v / (105*(v+1)^7) + (v-1)^9/(2*v*(v+1)^7)) := by
      field_simp
      nlinarith only [h]
    nlinarith only [hp, mul_nonneg (neg_nonneg.mpr (le_of_not_ge hq)) (sub_nonneg.mpr hu)]

end Mo360993Small

namespace Mo360993Small
open Real Set Filter MeasureTheory
open scoped Topology

def poly0 (a v L : ℝ) := (2 : ℝ) + (1 : ℝ)*v^1*L

noncomputable def jet0 (a x : ℝ) := Real.exp (-x^a) / x^0 * poly0 a (x^a) (Real.log (x^a))

def poly1 (a v L : ℝ) := (1 : ℝ)*a^1*v^1 + (-1 : ℝ)*a^1*v^1*L + (1 : ℝ)*a^1*v^2*L

noncomputable def jet1 (a x : ℝ) := Real.exp (-x^a) / x^2 * poly1 a (x^a) (Real.log (x^a))

def poly2 (a v L : ℝ) := (2 : ℝ)*a^1*v^1 + (-2 : ℝ)*a^1*v^1*L + (2 : ℝ)*a^1*v^2*L + (1 : ℝ)*a^2*v^1*L + (-3 : ℝ)*a^2*v^2*L + (1 : ℝ)*a^2*v^3*L

noncomputable def jet2 (a x : ℝ) := Real.exp (-x^a) / x^3 * poly2 a (x^a) (Real.log (x^a))

def poly3 (a v L : ℝ) := (6 : ℝ)*a^1*v^1 + (-6 : ℝ)*a^1*v^1*L + (6 : ℝ)*a^1*v^2*L + (5 : ℝ)*a^2*v^1*L + (-15 : ℝ)*a^2*v^2*L + (5 : ℝ)*a^2*v^3*L + (-1 : ℝ)*a^3*v^1 + (-1 : ℝ)*a^3*v^1*L + (3 : ℝ)*a^3*v^2 + (7 : ℝ)*a^3*v^2*L + (-1 : ℝ)*a^3*v^3 + (-6 : ℝ)*a^3*v^3*L + (1 : ℝ)*a^3*v^4*L

noncomputable def jet3 (a x : ℝ) := Real.exp (-x^a) / x^4 * poly3 a (x^a) (Real.log (x^a))

def poly4 (a v L : ℝ) := (24 : ℝ)*a^1*v^1 + (-24 : ℝ)*a^1*v^1*L + (24 : ℝ)*a^1*v^2*L + (26 : ℝ)*a^2*v^1*L + (-78 : ℝ)*a^2*v^2*L + (26 : ℝ)*a^2*v^3*L + (-9 : ℝ)*a^3*v^1 + (-9 : ℝ)*a^3*v^1*L + (27 : ℝ)*a^3*v^2 + (63 : ℝ)*a^3*v^2*L + (-9 : ℝ)*a^3*v^3 + (-54 : ℝ)*a^3*v^3*L + (9 : ℝ)*a^3*v^4*L + (2 : ℝ)*a^4*v^1 + (1 : ℝ)*a^4*v^1*L + (-14 : ℝ)*a^4*v^2 + (-15 : ℝ)*a^4*v^2*L + (12 : ℝ)*a^4*v^3 + (25 : ℝ)*a^4*v^3*L + (-2 : ℝ)*a^4*v^4 + (-10 : ℝ)*a^4*v^4*L + (1 : ℝ)*a^4*v^5*L

noncomputable def jet4 (a x : ℝ) := Real.exp (-x^a) / x^5 * poly4 a (x^a) (Real.log (x^a))

set_option maxHeartbeats 2400000 in
theorem jet_vderiv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t^a) (a*x^a/x) x := by
  convert Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne') using 1
  rw [Real.rpow_sub hx, Real.rpow_one]
  ring

set_option maxHeartbeats 2400000 in
theorem jet_logderiv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Real.log (t^a)) (a/x) x := by
  have hv := jet_vderiv a hx
  have hv' := Real.rpow_pos_of_pos hx a
  convert (hv.log hv'.ne') using 1
  field_simp

set_option maxHeartbeats 2400000 in
theorem jet0_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (jet0 a) (-x*jet1 a x) x := by
  have hv := jet_vderiv a hx
  have hl := jet_logderiv a hx
  have he := (hv.neg.exp).div ((hasDerivAt_id x).pow 0) (pow_ne_zero 0 hx.ne')
  have hd := he.mul ((hasDerivAt_const x (2 : ℝ)).add (((hasDerivAt_const x (1 : ℝ)).mul (hv.pow 1)).mul hl))
  unfold jet0 jet1 poly0 poly1
  convert! hd using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply, id_eq]
  field_simp
  ring

set_option maxHeartbeats 2400000 in
theorem jet1_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (jet1 a) (-jet2 a x) x := by
  have hv := jet_vderiv a hx
  have hl := jet_logderiv a hx
  have he := (hv.neg.exp).div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx.ne')
  have hd := he.mul (((((hasDerivAt_const x (1 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 1)).add ((((hasDerivAt_const x (-1 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 1)).mul hl)).add ((((hasDerivAt_const x (1 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 2)).mul hl))
  unfold jet1 jet2 poly1 poly2
  convert! hd using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply, id_eq]
  field_simp
  ring

set_option maxHeartbeats 2400000 in
theorem jet2_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (jet2 a) (-jet3 a x) x := by
  have hv := jet_vderiv a hx
  have hl := jet_logderiv a hx
  have he := (hv.neg.exp).div ((hasDerivAt_id x).pow 3) (pow_ne_zero 3 hx.ne')
  have hd := he.mul ((((((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 1)).add ((((hasDerivAt_const x (-2 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 1)).mul hl)).add ((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 2)).mul hl)).add ((((hasDerivAt_const x (1 : ℝ)).mul (hasDerivAt_const x (a^2))).mul (hv.pow 1)).mul hl)).add ((((hasDerivAt_const x (-3 : ℝ)).mul (hasDerivAt_const x (a^2))).mul (hv.pow 2)).mul hl)).add ((((hasDerivAt_const x (1 : ℝ)).mul (hasDerivAt_const x (a^2))).mul (hv.pow 3)).mul hl))
  unfold jet2 jet3 poly2 poly3
  convert! hd using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply, id_eq]
  field_simp
  ring

set_option maxHeartbeats 2400000 in
theorem jet3_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (jet3 a) (-jet4 a x) x := by
  have hv := jet_vderiv a hx
  have hl := jet_logderiv a hx
  have he := (hv.neg.exp).div ((hasDerivAt_id x).pow 4) (pow_ne_zero 4 hx.ne')
  have hd := he.mul (((((((((((((((hasDerivAt_const x (6 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 1)).add ((((hasDerivAt_const x (-6 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 1)).mul hl)).add ((((hasDerivAt_const x (6 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 2)).mul hl)).add ((((hasDerivAt_const x (5 : ℝ)).mul (hasDerivAt_const x (a^2))).mul (hv.pow 1)).mul hl)).add ((((hasDerivAt_const x (-15 : ℝ)).mul (hasDerivAt_const x (a^2))).mul (hv.pow 2)).mul hl)).add ((((hasDerivAt_const x (5 : ℝ)).mul (hasDerivAt_const x (a^2))).mul (hv.pow 3)).mul hl)).add (((hasDerivAt_const x (-1 : ℝ)).mul (hasDerivAt_const x (a^3))).mul (hv.pow 1))).add ((((hasDerivAt_const x (-1 : ℝ)).mul (hasDerivAt_const x (a^3))).mul (hv.pow 1)).mul hl)).add (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_const x (a^3))).mul (hv.pow 2))).add ((((hasDerivAt_const x (7 : ℝ)).mul (hasDerivAt_const x (a^3))).mul (hv.pow 2)).mul hl)).add (((hasDerivAt_const x (-1 : ℝ)).mul (hasDerivAt_const x (a^3))).mul (hv.pow 3))).add ((((hasDerivAt_const x (-6 : ℝ)).mul (hasDerivAt_const x (a^3))).mul (hv.pow 3)).mul hl)).add ((((hasDerivAt_const x (1 : ℝ)).mul (hasDerivAt_const x (a^3))).mul (hv.pow 4)).mul hl))
  unfold jet3 jet4 poly3 poly4
  convert! hd using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply, id_eq]
  field_simp
  ring

end Mo360993Small

open Real Set Filter MeasureTheory
open scoped Topology
namespace Mo360993Small

set_option maxHeartbeats 2400000 in
theorem jet4_nonneg {a t : ℝ} (ha : 0 < a) (hab : a ≤ 5/4) (ht : 0 < t) :
    0 ≤ jet4 a t := by
  let w := 5/(4*a)-1
  let v := t^a
  have hv : 0 < v := Real.rpow_pos_of_pos ht a
  have hw : 0 ≤ w := by
    dsimp [w]; rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  have h := log_polynomial_nonneg w v hw hv
  have hpoly : poly4 a v (Real.log v) = (a^4/625)*v*(P w v + Q w v * Real.log v) := by
    unfold poly4 P Q w
    field_simp
    ring
  change 0 ≤ Real.exp (-v)/t^5 * poly4 a v (Real.log v)
  rw [hpoly]
  positivity

set_option maxHeartbeats 2400000 in
theorem exp_poly_limit (n : ℕ) :
    Tendsto (fun v : ℝ => v^n*Real.exp (-v)*Real.log v) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+1))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le) (Real.log_nonneg hv)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    have h := Real.log_le_self (by linarith : 0 ≤ v)
    rw [pow_succ]
    nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg (by linarith : 0 ≤ v) n)
      (Real.exp_pos (-v)).le) (sub_nonneg.mpr h)]

set_option maxHeartbeats 2400000 in
theorem damped0_limit (a : ℝ) :
    Tendsto (fun v : ℝ => Real.exp (-v)*poly0 a v (Real.log v)) atTop (𝓝 0) := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul ((2 : ℝ)*a^0)
  have h1 := (exp_poly_limit 1).const_mul ((1 : ℝ)*a^0)
  convert! (h0.add h1) using 1
  · funext v; unfold poly0; ring
  · ring

set_option maxHeartbeats 2400000 in
theorem damped1_limit (a : ℝ) :
    Tendsto (fun v : ℝ => Real.exp (-v)*poly1 a v (Real.log v)) atTop (𝓝 0) := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul ((1 : ℝ)*a^1)
  have h1 := (exp_poly_limit 1).const_mul ((-1 : ℝ)*a^1)
  have h2 := (exp_poly_limit 2).const_mul ((1 : ℝ)*a^1)
  convert! ((h0.add h1).add h2) using 1
  · funext v; unfold poly1; ring
  · ring

set_option maxHeartbeats 2400000 in
theorem damped2_limit (a : ℝ) :
    Tendsto (fun v : ℝ => Real.exp (-v)*poly2 a v (Real.log v)) atTop (𝓝 0) := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul ((2 : ℝ)*a^1)
  have h1 := (exp_poly_limit 1).const_mul ((-2 : ℝ)*a^1)
  have h2 := (exp_poly_limit 2).const_mul ((2 : ℝ)*a^1)
  have h3 := (exp_poly_limit 1).const_mul ((1 : ℝ)*a^2)
  have h4 := (exp_poly_limit 2).const_mul ((-3 : ℝ)*a^2)
  have h5 := (exp_poly_limit 3).const_mul ((1 : ℝ)*a^2)
  convert! (((((h0.add h1).add h2).add h3).add h4).add h5) using 1
  · funext v; unfold poly2; ring
  · ring

set_option maxHeartbeats 2400000 in
theorem damped3_limit (a : ℝ) :
    Tendsto (fun v : ℝ => Real.exp (-v)*poly3 a v (Real.log v)) atTop (𝓝 0) := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul ((6 : ℝ)*a^1)
  have h1 := (exp_poly_limit 1).const_mul ((-6 : ℝ)*a^1)
  have h2 := (exp_poly_limit 2).const_mul ((6 : ℝ)*a^1)
  have h3 := (exp_poly_limit 1).const_mul ((5 : ℝ)*a^2)
  have h4 := (exp_poly_limit 2).const_mul ((-15 : ℝ)*a^2)
  have h5 := (exp_poly_limit 3).const_mul ((5 : ℝ)*a^2)
  have h6 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul ((-1 : ℝ)*a^3)
  have h7 := (exp_poly_limit 1).const_mul ((-1 : ℝ)*a^3)
  have h8 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul ((3 : ℝ)*a^3)
  have h9 := (exp_poly_limit 2).const_mul ((7 : ℝ)*a^3)
  have h10 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul ((-1 : ℝ)*a^3)
  have h11 := (exp_poly_limit 3).const_mul ((-6 : ℝ)*a^3)
  have h12 := (exp_poly_limit 4).const_mul ((1 : ℝ)*a^3)
  convert! ((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12) using 1
  · funext v; unfold poly3; ring
  · ring


noncomputable def compactP (t x : ℝ) := (t^4-6*t^2*x^2+8*t*x^3-3*x^4)/12
noncomputable def compactD (t x : ℝ) := (4*t^3-12*t*x^2+8*x^3)/12
noncomputable def compactDD (t x : ℝ) := (12*t^2-12*x^2)/12

set_option maxHeartbeats 2400000 in
theorem compactP_pos {x t : ℝ} (hx : 0 ≤ x) (ht : x ≤ t) : 0 ≤ compactP t x := by
  have he : compactP t x = (t-x)^3*(t+3*x)/12 := by unfold compactP; ring
  rw [he]
  exact div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht) _) (by linarith)) (by norm_num)

set_option maxHeartbeats 2400000 in
theorem compact_der (t x : ℝ) :
    HasDerivAt (fun t => compactP t x) (compactD t x) t ∧
    HasDerivAt (fun t => compactD t x) (compactDD t x) t ∧
    HasDerivAt (fun t => compactDD t x) (2*t) t := by
  have h := hasDerivAt_id t
  unfold compactP compactD compactDD
  refine ⟨?_, ?_, ?_⟩
  · convert! (((((h.pow 4).sub (((h.pow 2).const_mul 6).mul_const (x^2))).add
      ((h.const_mul 8).mul_const (x^3))).sub_const (3*x^4)).div_const 12) using 1 <;> dsimp <;> ring
  · convert! (((((h.pow 3).const_mul 4).sub ((h.const_mul 12).mul_const (x^2))).add_const (8*x^3)).div_const 12) using 1 <;> dsimp <;> ring
  · convert! ((((h.pow 2).const_mul 12).sub_const (12*x^2)).div_const 12) using 1 <;> dsimp <;> ring

noncomputable def primitive (a x t : ℝ) :=
  compactP t x * jet3 a t + compactD t x * jet2 a t + compactDD t x * jet1 a t + 2*jet0 a t

set_option maxHeartbeats 2400000 in
theorem primitive_der {t : ℝ} (a x : ℝ) (ht : 0 < t) :
    HasDerivAt (primitive a x) (-(compactP t x * jet4 a t)) t := by
  obtain ⟨h₀,h₁,h₂⟩ := compact_der t x
  have d := (((h₀.mul (jet3_deriv a ht)).add (h₁.mul (jet2_deriv a ht))).add
    (h₂.mul (jet1_deriv a ht))).add ((jet0_deriv a ht).const_mul 2)
  unfold primitive
  convert! d using 1
  try simp only [Pi.add_apply, Pi.mul_apply]
  ring

set_option maxHeartbeats 2400000 in
theorem primitive_limit {a : ℝ} (ha : 0 < a) (x : ℝ) : Tendsto (primitive a x) atTop (𝓝 0) := by
  have h := tendsto_rpow_atTop ha
  have hz : Tendsto (fun t : ℝ => x/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hP := (((((tendsto_const_nhds (x := (1 : ℝ))).sub ((hz.pow 2).const_mul 6)).add
    ((hz.pow 3).const_mul 8)).sub ((hz.pow 4).const_mul 3)).div_const 12)
  have hD := ((((tendsto_const_nhds (x := (4 : ℝ))).sub ((hz.pow 2).const_mul 12)).add
    ((hz.pow 3).const_mul 8)).div_const 12)
  have hDD := ((tendsto_const_nhds (x := (12 : ℝ))).sub ((hz.pow 2).const_mul 12)).div_const 12
  have H := (((hP.mul ((damped3_limit a).comp h)).add (hD.mul ((damped2_limit a).comp h))).add
    (hDD.mul ((damped1_limit a).comp h))).add (((damped0_limit a).comp h).const_mul 2)
  apply Tendsto.congr' _ (by simpa using H)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  try simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply]
  unfold primitive compactP compactD compactDD jet0 jet1 jet2 jet3
  field_simp <;> ring

set_option maxHeartbeats 2400000 in
theorem kernel_mixture {a x : ℝ} (ha : 0 < a) (hab : a ≤ 5/4) (hx : 0 < x) :
    IntegrableOn (fun t => compactP t x * jet4 a t) (Ioi x) ∧
    (∫ t in Ioi x, compactP t x * jet4 a t) = 2*jet0 a x := by
  have hd : ∀ t ∈ Ici x, HasDerivAt (fun t => -primitive a x t) (compactP t x * jet4 a t) t := by
    intro t ht
    convert! ((primitive_der a x (hx.trans_le ht)).neg) using 1
    ring
  have hs : ∀ t ∈ Ioi x, 0 ≤ compactP t x * jet4 a t :=
    fun t ht => mul_nonneg (compactP_pos hx.le (le_of_lt ht)) (jet4_nonneg ha hab (hx.trans ht))
  have hl : Tendsto (fun t => -primitive a x t) atTop (𝓝 0) := by simpa using (primitive_limit ha x).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hs hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hs hl]
  unfold primitive compactP compactD compactDD
  ring
end Mo360993Small

namespace Mo360993Small
open Real Set Filter MeasureTheory

noncomputable def compactPoly (t x : ℝ) := (t^4-6*t^2*x^2+8*t*x^3-3*x^4)/12
noncomputable def cosineProfile (z : ℝ) :=
  if z = 0 then (1/30 : ℝ) else 2*(z*(2+Real.cos z)-3*Real.sin z)/z^5

noncomputable def sinePoly (t w x : ℝ) := (t^4/(12*w)+t^2/w^3-6/w^5)*x^0 + (-4*t/w^3)*x^1 + (-t^2/(2*w)+3/w^3)*x^2 + (2*t/(3*w))*x^3 + (-1/(4*w))*x^4

noncomputable def cosPoly (t w x : ℝ) := (-4*t/w^4)*x^0 + (-t^2/w^2+6/w^4)*x^1 + (2*t/w^2)*x^2 + (-1/w^2)*x^3

noncomputable def zeroPoly (t x : ℝ) := (t^4/12)*x^1 + (-t^2/6)*x^3 + (t/6)*x^4 + (-1/20)*x^5

set_option maxHeartbeats 2400000 in
theorem cosineProfile_even (z : ℝ) : cosineProfile |z| = cosineProfile z := by
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz]
  rw [abs_of_nonpos hz]
  unfold cosineProfile
  by_cases h : z = 0
  · simp [h]
  simp only [neg_eq_zero, h, ↓reduceIte, Real.cos_neg, Real.sin_neg]
  ring

set_option maxHeartbeats 2400000 in
theorem compact_cosine_integral (t w : ℝ) (ht : 0 < t) :
    (∫ x in (0 : ℝ)..t, Real.cos (w*x)*compactPoly t x) = t^5*cosineProfile |w*t| := by
  rw [cosineProfile_even]
  have hi : IntervalIntegrable (fun x : ℝ => Real.cos (w*x)*compactPoly t x) volume 0 t :=
    Continuous.intervalIntegrable (by unfold compactPoly; fun_prop) _ _
  by_cases hw : w = 0
  · subst w
    simp only [zero_mul, Real.cos_zero, one_mul, cosineProfile, if_true]
    have hd (x : ℝ) : HasDerivAt (zeroPoly t) (compactPoly t x) x := by
      unfold zeroPoly compactPoly
      convert! ((((((hasDerivAt_id x).pow 1).const_mul (t^4/12 : ℝ)).add (((hasDerivAt_id x).pow 3).const_mul (-t^2/6 : ℝ))).add (((hasDerivAt_id x).pow 4).const_mul (t/6 : ℝ))).add (((hasDerivAt_id x).pow 5).const_mul (-1/20 : ℝ))) using 1
      simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, id_eq]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by unfold compactPoly; fun_prop) _ _)]
    unfold zeroPoly; ring
  have hd (x : ℝ) : HasDerivAt (fun y => Real.sin (w*y)*sinePoly t w y + Real.cos (w*y)*cosPoly t w y)
      (Real.cos (w*x)*compactPoly t x) x := by
    have hs := (((((((hasDerivAt_id x).pow 0).const_mul (t^4/(12*w)+t^2/w^3-6/w^5 : ℝ)).add (((hasDerivAt_id x).pow 1).const_mul (-4*t/w^3 : ℝ))).add (((hasDerivAt_id x).pow 2).const_mul (-t^2/(2*w)+3/w^3 : ℝ))).add (((hasDerivAt_id x).pow 3).const_mul (2*t/(3*w) : ℝ))).add (((hasDerivAt_id x).pow 4).const_mul (-1/(4*w) : ℝ)))
    have hc := ((((((hasDerivAt_id x).pow 0).const_mul (-4*t/w^4 : ℝ)).add (((hasDerivAt_id x).pow 1).const_mul (-t^2/w^2+6/w^4 : ℝ))).add (((hasDerivAt_id x).pow 2).const_mul (2*t/w^2 : ℝ))).add (((hasDerivAt_id x).pow 3).const_mul (-1/w^2 : ℝ)))
    have h := (hasDerivAt_id x).const_mul w
    unfold compactPoly sinePoly cosPoly
    convert! ((h.sin.mul hs).add (h.cos.mul hc)) using 1
    simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, id_eq]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  unfold cosineProfile cosPoly sinePoly
  simp only [mul_zero, Real.sin_zero, zero_mul, Real.cos_zero, one_mul, if_neg (mul_ne_zero hw ht.ne')]
  field_simp
  ring
end Mo360993Small

namespace Mo360993Small
open Real Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable def triangle (a x t : ℝ) := if x < t then compactP t x * jet4 a t else 0

set_option maxHeartbeats 2400000 in
theorem triangle_meas (a : ℝ) : Measurable (fun p : ℝ × ℝ => triangle a p.1 p.2) := by
  unfold triangle jet4 compactP poly4
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const

set_option maxHeartbeats 2400000 in
theorem triangle_integral {a x : ℝ} (ha : 0 < a) (hab : a ≤ 5/4) (hx : 0 < x) :
    IntegrableOn (triangle a x) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), triangle a x t) = 2*jet0 a x := by
  have h := kernel_mixture ha hab hx
  have he : triangle a x = (Ioi x).indicator (fun t => compactP t x * jet4 a t) := by
    funext t; rfl
  rw [he]
  simpa only [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_left.mpr hx.le] using h

set_option maxHeartbeats 2400000 in
theorem log_factor_bound (u : ℝ) (hu : 0 < u) :
    |2 + u * Real.log u| ≤ 11 * Real.exp (u/2) := by
  have h₁ := Real.log_le_sub_one_of_pos hu
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at h₂
  have hmul := mul_le_mul_of_nonneg_left h₂ hu.le
  rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at hmul
  have he := Real.pow_div_factorial_le_exp (u/2) (by positivity) 2
  norm_num at he
  have hge : 1 ≤ Real.exp (u/2) := Real.one_le_exp (by positivity)
  apply abs_le.mpr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₁ hu.le]

set_option maxHeartbeats 2400000 in
theorem jet0_integrable {a : ℝ} (ha : 0 < a) : IntegrableOn (jet0 a) (Ioi 0) := by
  have he := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) ha (b := 1/2) (by norm_num)
  simp only [Real.rpow_zero, one_mul] at he
  apply (he.const_mul 11).mono' (by unfold jet0 poly0; fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  let v := x^a
  have hv : 0 < v := Real.rpow_pos_of_pos hx a
  simp only [jet0, pow_zero, div_one, poly0, pow_one, one_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-v)*(11*Real.exp (v/2)) :=
      mul_le_mul_of_nonneg_left (log_factor_bound v hv) (Real.exp_pos _).le
    _ = 11*Real.exp (-(1/2)*v) := by
      rw [show -(1/2)*v = -v+v/2 by ring, Real.exp_add]; ring

set_option maxHeartbeats 2400000 in
theorem triangle_swap {a : ℝ} (ha : 0 < a) (hab : a ≤ 5/4) :
    Integrable (fun p : ℝ × ℝ => triangle a p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff (triangle_meas a).aestronglyMeasurable]
  have hp := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  refine ⟨hp.mono (fun x hx => (triangle_integral ha hab hx).1), ?_⟩
  apply ((jet0_integrable ha).const_mul 2).congr
  filter_upwards [hp] with x hx
  rw [← (triangle_integral ha hab hx).2]
  apply integral_congr_ae
  filter_upwards [hp] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg]
  unfold triangle
  split_ifs with h
  · exact mul_nonneg (compactP_pos (le_of_lt hx) h.le) (jet4_nonneg ha hab ht)
  · rfl

set_option maxHeartbeats 2400000 in
theorem triangle_cosine (a w t : ℝ) (ht : 0 < t) :
    (∫ x in Ioi (0 : ℝ), Real.cos (w*x)*triangle a x t) =
      (t^5*jet4 a t)*cosineProfile |w*t| := by
  have he : (fun x => Real.cos (w*x)*triangle a x t) = (Iio t).indicator
      (fun x => (Real.cos (w*x)*compactPoly t x)*jet4 a t) := by
    funext x; by_cases hx : x < t <;> simp [triangle, Set.indicator, hx, compactP, compactPoly, mul_assoc]
  rw [he, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hi : Iio t ∩ Ioi (0 : ℝ) = Ioo 0 t := by ext x; exact and_comm
  rw [hi, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_mul_const, compact_cosine_integral t w ht]
  ring

set_option maxHeartbeats 2400000 in
theorem spectral_small {a : ℝ} (ha : 0 < a) (hab : a ≤ 5/4) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ w : ℝ, (∫ x : ℝ, Real.cos (w*x)*jet0 a |x|) = ∫ t, cosineProfile |w*t| ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let ρ (t : ℝ) := t^5*jet4 a t
  have hp : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hρpos : 0 ≤ᵐ[ν] ρ := hp.mono (fun t ht => mul_nonneg (pow_nonneg ht.le _) (jet4_nonneg ha hab ht))
  have hρmeas : Measurable ρ := by unfold ρ jet4 poly4; fun_prop
  have hij := triangle_swap ha hab
  have hρint : Integrable ρ ν := by
    apply (hij.integral_prod_right.const_mul 30).congr
    filter_upwards [hp] with t ht
    have he := triangle_cosine a 0 t ht
    simp only [zero_mul, Real.cos_zero, one_mul, abs_zero, cosineProfile, if_true] at he
    dsimp only [ρ]; rw [he]; ring
  refine ⟨ν.withDensity (fun t => ENNReal.ofReal (ρ t)), ⟨?_⟩, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt hρint.2
  intro w
  have he : (∫ x : ℝ, Real.cos (w*x)*jet0 a |x|) =
      2 * ∫ x in Ioi (0 : ℝ), Real.cos (w*x)*jet0 a x := by
    rw [← integral_comp_abs]
    apply integral_congr_ae
    filter_upwards with x
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, mul_neg, Real.cos_neg]
  have hs : Integrable (Function.uncurry (fun x t : ℝ => Real.cos (w*x)*triangle a x t)) (ν.prod ν) := by
    apply hij.bdd_mul (c := 1)
    · exact (by fun_prop : Measurable (fun p : ℝ × ℝ => Real.cos (w*p.1))).aestronglyMeasurable
    · exact .of_forall (fun p => by simpa using Real.abs_cos_le_one (w*p.1))
  rw [he, ← integral_const_mul, integral_withDensity_eq_integral_toReal_smul hρmeas.ennreal_ofReal
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  calc
    _ = ∫ x, ∫ t, Real.cos (w*x)*triangle a x t ∂ν ∂ν := by
      apply integral_congr_ae
      filter_upwards [hp] with x hx
      rw [integral_const_mul, (triangle_integral ha hab hx).2]
      ring
    _ = _ := by
      rw [integral_integral_swap hs]
      apply integral_congr_ae
      filter_upwards [hp, hρpos] with t ht ht'
      rw [triangle_cosine a w t ht, ENNReal.toReal_ofReal ht', smul_eq_mul]

end Mo360993Small

theorem Mo360993Full.small : OMA.R_mo_360993_R1.H1 := by
  intro a ha hab
  obtain ⟨μ, hμ, h⟩ := Mo360993Small.spectral_small ha hab
  refine ⟨μ, hμ, ?_⟩
  intro w
  specialize h (-2*Real.pi*w)
  convert! h using 1
  · apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    have he : -2*Real.pi*x*w = -2*Real.pi*w*x := by ring
    rw [he]
    simp [Mo360993Small.jet0, Mo360993Small.poly0]
  · apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    have he : -2*Real.pi*w*t = -(2*Real.pi*w*t) := by ring
    simp [Mo360993Small.cosineProfile, he]
end

section
section
/-
The Bernstein-Widder representation below is adapted from work of the Tau Ceti contributors,
Copyright (c) 2026. Source revision afb1aacb3632d3236eee756ea1683290c07270a3:
https://github.com/TauCetiProject/TauCeti/tree/afb1aacb3632d3236eee756ea1683290c07270a3
This version collects the required results in one compilation unit and ports them to the
project's pinned Mathlib. The copula comparison follows those results. The license for the
Tau Ceti portions follows.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- TauCeti.Analysis.Calculus.IteratedDerivWithin -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



/-!
# Generic lemmas for iterated derivatives within sets

This file records calculus lemmas about `iteratedDerivWithin` that are independent of any
completely-monotone or Bernstein-function structure.

## Main declarations

* `TauCeti.ContDiffOn.hasDerivAt_iteratedDerivWithin`: differentiability of an
  `iteratedDerivWithin` on a neighbourhood inside a unique-differentiability set.
For the plain fundamental-theorem identity on a compact interval use Mathlib's
`intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc` together with
`iteratedDerivWithin_one`.
-/


open Set Filter
open scoped ContDiff Topology

namespace TauCeti


end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Basic -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/







/-!
# Completely monotone functions

A function `f : ℝ → ℝ` is *completely monotone* if it is smooth on the closed half-line
`[0, ∞)` and its iterated derivatives there alternate in sign:
`(-1)ⁿ f⁽ⁿ⁾(t) ≥ 0` for every `n` and every `t ≥ 0`. Equivalently `f` is nonnegative,
nonincreasing, convex, and so on through every order. Bernstein's theorem identifies the
completely monotone functions on the *open* half-line `(0, ∞)` with the Laplace transforms of
positive measures on `[0, ∞)`. Demanding smoothness up to the boundary point `0`, as we do
here, is a genuine strengthening: it carves out the subclass whose representing measure has
every moment finite. (It thereby excludes some Laplace transforms of finite measures, such as
`t ↦ ∫₀^∞ e^{-x t} (1 + x)⁻² dx`, which is finite at `0` yet has `f'(0⁺) = -∞`.) The
prototypes `t ↦ e^{-x t}` (`x ≥ 0`) are the extreme rays out of which Bernstein's theorem
builds the general member.

The smoothness clause is essential and is not folded into the sign condition: an iterated
derivative defaults to a junk value where the function fails to be differentiable, so
without it a badly behaved `f` could satisfy `0 ≤ 0` vacuously. We phrase the sign condition
through `iteratedDerivWithin _ (Set.Ici 0)`, the derivative *within* the closed half-line,
which is the object that pairs cleanly with `ContDiffOn` (in particular at the boundary
point `0`); on the open half-line it agrees with the ordinary iterated derivative.

## Main declarations

* `TauCeti.IsCompletelyMonotone`: the predicate that `f` is smooth and sign-alternating on
  `[0, ∞)`.
* `TauCeti.IsCompletelyMonotone.congr`: complete monotonicity only depends on the values of the
  function on `[0, ∞)`.
* `TauCeti.IsCompletelyMonotone.nonneg`, `TauCeti.IsCompletelyMonotone.derivWithin_nonpos`,
  `TauCeti.IsCompletelyMonotone.antitoneOn`: a completely monotone function is nonnegative
  and nonincreasing on `[0, ∞)`.
* `TauCeti.IsCompletelyMonotoneOnIci.exists_nonneg_tendsto_atTop`,
  `TauCeti.IsCompletelyMonotoneOnIci.le_of_tendsto_atTop`: order-limit consequences of
  nonnegativity and monotonicity on `[0, ∞)`.
* `TauCeti.IsCompletelyMonotone.neg_one_pow_mul_iteratedDeriv_nonneg`: on the open half-line,
  the sign condition also holds for ordinary iterated derivatives.
* `TauCeti.IsCompletelyMonotone.add`, `TauCeti.IsCompletelyMonotone.sum`,
  `TauCeti.IsCompletelyMonotone.smul`: closure under addition, finite sums, and nonnegative
  scalar multiples.
* `TauCeti.IsCompletelyMonotoneOnIoi`: the open-half-line analogue, using ordinary iterated
  derivatives on `(0, ∞)`.
* `TauCeti.IsCompletelyMonotoneOnIci`: the closed-half-line predicate used by the
  finite-measure Hausdorff--Bernstein--Widder theorem: continuity on `[0, ∞)` plus complete
  monotonicity on `(0, ∞)`.
* `TauCeti.isCompletelyMonotone_const`: a nonnegative constant is completely monotone.
* `TauCeti.isCompletelyMonotone_exp_neg_mul`: the building block `t ↦ e^{-x t}` for `x ≥ 0`.

## References

* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*
  (de Gruyter, 2nd ed. 2012).
-/


open Set Filter
open scoped ContDiff Topology

namespace TauCeti

/-- A function `f : ℝ → ℝ` is **completely monotone** if it is `C^∞` on the closed half-line
`[0, ∞)` and its iterated derivatives within `[0, ∞)` alternate in sign:
`0 ≤ (-1)ⁿ f⁽ⁿ⁾(t)` for every `n` and every `t ≥ 0`. The smoothness clause prevents the sign
condition from being satisfied vacuously by a junk iterated derivative. -/
def IsCompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ici 0) ∧
    ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ n * iteratedDerivWithin n f (Ici 0) t

/-- `IsCompletelyMonotone f` unfolds to its defining conjunction: `f` is `C^∞` on `[0, ∞)`
and its iterated derivatives within `[0, ∞)` alternate in sign. -/
lemma isCompletelyMonotone_iff {f : ℝ → ℝ} :
    IsCompletelyMonotone f ↔
      ContDiffOn ℝ ∞ f (Ici 0) ∧
        ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ n * iteratedDerivWithin n f (Ici 0) t :=
  Iff.rfl

/-- Completely monotone functions are exactly absolutely monotone functions after reflecting the
closed half-line through zero. -/
lemma isCompletelyMonotone_iff_absolutelyMonotoneOn_comp_neg {f : ℝ → ℝ} :
    IsCompletelyMonotone f ↔ AbsolutelyMonotoneOn (fun u => f (-u)) (Iic 0) := by
  rw [isCompletelyMonotone_iff,
    AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg (uniqueDiffOn_Iic 0)]
  constructor
  -- Reflect smoothness and the alternating-sign condition from `[0, ∞)` to `(-∞, 0]`.
  · rintro ⟨hcont, hsign⟩
    refine ⟨?_, fun n u hu => ?_⟩
    · have hpre : ((-ContinuousLinearMap.id ℝ ℝ) ⁻¹' Ici 0) = Iic 0 := by
        ext x
        simp
      rw [← hpre]
      simpa [Function.comp_def] using
        hcont.comp_continuousLinearMap (-ContinuousLinearMap.id ℝ ℝ)
    · rw [iteratedDerivWithin_comp_neg (n := n) (f := f) (s := Iic 0) u]
      have hset : (-Iic (0 : ℝ) : Set ℝ) = Ici 0 := by
        ext x
        simp
      rw [hset]
      simpa [smul_eq_mul] using hsign n (-u) (neg_nonneg.mpr hu)
  -- Reflect the absolutely-monotone data back to the original closed half-line.
  · rintro ⟨hcont, hsign⟩
    refine ⟨?_, fun n t ht => ?_⟩
    · have hpre : ((-ContinuousLinearMap.id ℝ ℝ) ⁻¹' Iic 0) = Ici 0 := by
        ext x
        simp
      rw [← hpre]
      simpa [Function.comp_def] using
        hcont.comp_continuousLinearMap (-ContinuousLinearMap.id ℝ ℝ)
    · have hsign' := hsign n (-t) (mem_Iic.mpr (neg_nonpos.mpr ht))
      rw [iteratedDerivWithin_comp_neg (n := n) (f := f) (s := Iic 0) (-t)] at hsign'
      have hset : (-Iic (0 : ℝ) : Set ℝ) = Ici 0 := by
        ext x
        simp
      rw [hset] at hsign'
      simpa [smul_eq_mul] using hsign'

namespace IsCompletelyMonotone

variable {f g : ℝ → ℝ}

/-- A completely monotone function is `C^∞` on `[0, ∞)`. -/
lemma contDiffOn (hf : IsCompletelyMonotone f) : ContDiffOn ℝ ∞ f (Ici 0) := hf.1

/-- The sign-alternation property of the iterated derivatives of a completely monotone
function: `0 ≤ (-1)ⁿ f⁽ⁿ⁾(t)` for every `n` and every `t ≥ 0`. -/
lemma neg_one_pow_mul_iteratedDerivWithin_nonneg (hf : IsCompletelyMonotone f) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ (-1) ^ n * iteratedDerivWithin n f (Ici 0) t := hf.2 n t ht

/-- On the open half-line, the completely monotone sign condition can be read using ordinary
iterated derivatives instead of derivatives within `[0, ∞)`. -/
lemma neg_one_pow_mul_iteratedDeriv_nonneg (hf : IsCompletelyMonotone f) (n : ℕ) {t : ℝ}
    (ht : 0 < t) : 0 ≤ (-1) ^ n * iteratedDeriv n f t := by
  have hnhds : Ici (0 : ℝ) ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioi.mem_nhds ht) Ioi_subset_Ici_self
  have hcont : ContDiffAt ℝ (n : WithTop ℕ∞) f t :=
    (hf.contDiffOn.contDiffAt hnhds).of_le (by exact_mod_cast le_top)
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcont
    (mem_Ici.mpr ht.le)]
  exact hf.neg_one_pow_mul_iteratedDerivWithin_nonneg n ht.le



/-- Complete monotonicity is determined by the values of the function on `[0, ∞)`: if `g` agrees
with a completely monotone `f` throughout `[0, ∞)`, then `g` is completely monotone too. Both the
smoothness clause and the sign condition only see the function within `[0, ∞)`. -/
lemma congr (hf : IsCompletelyMonotone f) (h : Set.EqOn g f (Ici 0)) :
    IsCompletelyMonotone g := by
  refine ⟨hf.contDiffOn.congr fun x hx => h hx, fun n t ht => ?_⟩
  rw [iteratedDerivWithin_congr h (mem_Ici.mpr ht)]
  exact hf.neg_one_pow_mul_iteratedDerivWithin_nonneg n ht


end IsCompletelyMonotone

namespace IsCompletelyMonotone

variable {f g : ℝ → ℝ}


/-- Completely monotone functions are closed under addition. -/
lemma add (hf : IsCompletelyMonotone f) (hg : IsCompletelyMonotone g) :
    IsCompletelyMonotone (f + g) := by
  rw [isCompletelyMonotone_iff_absolutelyMonotoneOn_comp_neg]
  convert (isCompletelyMonotone_iff_absolutelyMonotoneOn_comp_neg.mp hf).add
    (isCompletelyMonotone_iff_absolutelyMonotoneOn_comp_neg.mp hg) using 1
  ext u
  simp [Pi.add_apply]

end IsCompletelyMonotone

/-- A nonnegative constant function is completely monotone. -/
lemma isCompletelyMonotone_const {c : ℝ} (hc : 0 ≤ c) :
    IsCompletelyMonotone (fun _ : ℝ => c) := by
  refine ⟨contDiffOn_const, fun n t _ => ?_⟩
  rcases n with _ | n
  · simpa [iteratedDerivWithin_const] using hc
  · simp [iteratedDerivWithin_const]

/-- Complete monotonicity on the open half-line `(0, ∞)`: the function is `C^∞` there and its
ordinary iterated derivatives alternate in sign. This is the version used for derivatives of
Bernstein functions, whose right derivatives need not be finite at `0`. -/
def IsCompletelyMonotoneOnIoi (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧
    ∀ n : ℕ, ∀ t : ℝ, 0 < t → 0 ≤ (-1) ^ n * iteratedDeriv n f t

namespace IsCompletelyMonotoneOnIoi

variable {f g : ℝ → ℝ}

/-- A completely monotone function on `(0, ∞)` is smooth there. -/
lemma contDiffOn (hf : IsCompletelyMonotoneOnIoi f) : ContDiffOn ℝ ∞ f (Ioi 0) := hf.1

/-- The sign-alternation property on `(0, ∞)`. -/
lemma neg_one_pow_mul_iteratedDeriv_nonneg (hf : IsCompletelyMonotoneOnIoi f) (n : ℕ) {t : ℝ}
    (ht : 0 < t) : 0 ≤ (-1) ^ n * iteratedDeriv n f t := hf.2 n t ht




/-- Complete monotonicity on `(0, ∞)` is preserved by pointwise equality there. -/
lemma congr (hf : IsCompletelyMonotoneOnIoi f) (h : Set.EqOn g f (Ioi 0)) :
    IsCompletelyMonotoneOnIoi g := by
  refine ⟨hf.contDiffOn.congr fun x hx => h hx, fun n t ht => ?_⟩
  rw [Filter.EventuallyEq.iteratedDeriv_eq n (h.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht))]
  exact hf.neg_one_pow_mul_iteratedDeriv_nonneg n ht

/-- Complete monotonicity on `(0, ∞)` is closed under addition. -/
lemma add (hf : IsCompletelyMonotoneOnIoi f) (hg : IsCompletelyMonotoneOnIoi g) :
    IsCompletelyMonotoneOnIoi (f + g) := by
  refine ⟨hf.contDiffOn.add hg.contDiffOn, fun n t ht => ?_⟩
  rw [iteratedDeriv_add
    ((hf.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by exact_mod_cast le_top))
    ((hg.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by exact_mod_cast le_top))]
  simpa [mul_add] using add_nonneg (hf.neg_one_pow_mul_iteratedDeriv_nonneg n ht)
    (hg.neg_one_pow_mul_iteratedDeriv_nonneg n ht)

/-- The closed-half-line Tau Ceti predicate restricts to complete monotonicity on `(0, ∞)`. -/
lemma _root_.TauCeti.IsCompletelyMonotone.isCompletelyMonotoneOnIoi
    (hf : IsCompletelyMonotone f) : IsCompletelyMonotoneOnIoi f :=
  ⟨hf.contDiffOn.mono Ioi_subset_Ici_self,
    fun n _ ht => hf.neg_one_pow_mul_iteratedDeriv_nonneg n ht⟩


end IsCompletelyMonotoneOnIoi

/-! ## Closed-half-line complete monotonicity -/

/-- Roadmap-level complete monotonicity on the closed half-line.

This is the classical finite-measure hypothesis: the function is continuous on `[0, ∞)` and
completely monotone on the open half-line `(0, ∞)`. It is weaker at the endpoint than the existing
`IsCompletelyMonotone`, which requires all derivatives within `[0, ∞)` to exist at `0`. -/
def IsCompletelyMonotoneOnIci (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ IsCompletelyMonotoneOnIoi f

namespace IsCompletelyMonotoneOnIci

variable {f g : ℝ → ℝ}

/-- A closed-half-line completely monotone function is continuous on `[0, ∞)`. -/
lemma continuousOn (hf : IsCompletelyMonotoneOnIci f) : ContinuousOn f (Ici 0) := hf.1

/-- A closed-half-line completely monotone function is completely monotone on `(0, ∞)`. -/
lemma isCompletelyMonotoneOnIoi (hf : IsCompletelyMonotoneOnIci f) :
    IsCompletelyMonotoneOnIoi f := hf.2


/-- Closed-half-line complete monotonicity is closed under addition. -/
lemma add (hf : IsCompletelyMonotoneOnIci f) (hg : IsCompletelyMonotoneOnIci g) :
    IsCompletelyMonotoneOnIci (f + g) :=
  ⟨hf.continuousOn.add hg.continuousOn,
    hf.isCompletelyMonotoneOnIoi.add hg.isCompletelyMonotoneOnIoi⟩








/-- Closed-half-line complete monotonicity is determined by values on `[0, ∞)`. -/
lemma congr (hf : IsCompletelyMonotoneOnIci f) (h : EqOn g f (Ici 0)) :
    IsCompletelyMonotoneOnIci g := by
  refine ⟨hf.continuousOn.congr fun x hx => h hx, ?_⟩
  exact hf.isCompletelyMonotoneOnIoi.congr fun x hx => h (Ioi_subset_Ici_self hx)

end IsCompletelyMonotoneOnIci




namespace IsCompletelyMonotoneOnIci

variable {f : ℝ → ℝ}



end IsCompletelyMonotoneOnIci

namespace IsCompletelyMonotone

variable {f : ℝ → ℝ}


end IsCompletelyMonotone

end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Laplace.Kernel -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



/-!
# The Laplace kernel on `ℝ≥0`

The exponential kernel `p ↦ e^{-xp}` of the Laplace transform on `ℝ≥0`, as a plain function
and as a bundled bounded continuous function, together with its basic bounds and its
integrability against finite measures. This lightweight module is shared by the Chafaï
approximating-measure machinery and the Laplace-representation theory, which otherwise do not
depend on each other.

## Main declarations

* `TauCeti.laplaceKernelBoundedContinuous`: the kernel as a bounded continuous function.
* `TauCeti.integrable_exp_neg_mul`: the kernel is integrable against any finite measure.
-/


open MeasureTheory
open scoped BoundedContinuousFunction NNReal

namespace TauCeti

/-- The Laplace kernel `p ↦ e^{-tp}` is continuous in the coordinate variable. -/
lemma continuous_exp_neg_mul (t : ℝ) :
    Continuous fun x : ℝ≥0 => Real.exp (-(t * (x : ℝ))) := by
  fun_prop

/-- For `0 ≤ x` the Laplace kernel is bounded by `1` on `ℝ≥0`. -/
lemma exp_neg_mul_le_one {x : ℝ} (hx : 0 ≤ x) (p : ℝ≥0) :
    Real.exp (-(x * (p : ℝ))) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hx p.coe_nonneg)

/-- The Laplace kernel as a bundled bounded continuous test function of the nonnegative
variable `p`, for fixed nonnegative `x`. -/
noncomputable def laplaceKernelBoundedContinuous {x : ℝ} (hx : 0 ≤ x) : ℝ≥0 →ᵇ ℝ where
  toFun := fun p => Real.exp (-(x * (p : ℝ)))
  continuous_toFun := continuous_exp_neg_mul x
  map_bounded' :=
    ⟨1, fun p q => by
      rw [Real.dist_eq]
      have hp0 : 0 < Real.exp (-(x * (p : ℝ))) := Real.exp_pos _
      have hp1 := exp_neg_mul_le_one hx p
      have hq0 : 0 < Real.exp (-(x * (q : ℝ))) := Real.exp_pos _
      have hq1 := exp_neg_mul_le_one hx q
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩

/-- The bundled Laplace kernel evaluates to the usual exponential kernel on `ℝ≥0`. -/
@[simp]
lemma laplaceKernelBoundedContinuous_apply {x : ℝ} (hx : 0 ≤ x) (p : ℝ≥0) :
    laplaceKernelBoundedContinuous hx p = Real.exp (-(x * (p : ℝ))) := by
  rw [laplaceKernelBoundedContinuous]; rfl

/-- **The Laplace kernel is integrable against a finite measure.** For `0 ≤ x` the kernel
`p ↦ e^{-xp}` is bounded and continuous on `ℝ≥0`, hence integrable against any finite measure. -/
lemma integrable_exp_neg_mul (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun p : ℝ≥0 => Real.exp (-(x * (p : ℝ)))) μ := by
  have h := (laplaceKernelBoundedContinuous hx).integrable μ
  rwa [funext (laplaceKernelBoundedContinuous_apply hx)] at h

end TauCeti
end

/- TauCeti.Probability.Moments.Determinacy -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/





/-!
# Moment determinacy of finite measures with finite exponential moments

A finite measure on `ℝ` whose exponential moments are finite in a neighbourhood of the origin is
determined by its sequence of polynomial moments `∫ xⁿ dμ`.  This is the analytic engine behind the
completeness step (**B1**) of the `OrthogonalL2Bases` roadmap
(`TauCetiRoadmap/OrthogonalL2Bases/README.md`, *Part B1 — Completeness toolkit (moment
determinacy)*): the roadmap's `ae_eq_zero_of_forall_moment_eq_zero`-style lemmas rest on the fact
that "vanishing moments" pins a distribution down, which for finite measures is exactly the
determinacy result proved here.

The mechanism is the one the roadmap describes — the (complex) moment-generating function is
analytic on a strip around the imaginary axis, and its Taylor coefficients at `0` are the moments,
so matching moments force the two functions to agree, hence the characteristic functions agree and
the measures coincide.  The proof stays inside Mathlib's `ProbabilityTheory.complexMGF` /
`MeasureTheory.charFun` API:

* `ProbabilityTheory.analyticAt_complexMGF` and `analyticOnNhd_complexMGF` supply the analyticity
  on the strip `{z | z.re ∈ interior (integrableExpSet id μ)}`;
* `ProbabilityTheory.iteratedDeriv_complexMGF` identifies the `n`-th derivative at `0` with the
  `n`-th complex moment;
* the identity principle (`analyticOrderAt_eq_top`,
  `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) propagates equality from `0` to the whole
  strip, in particular to the imaginary axis;
* `ProbabilityTheory.complexMGF_id_mul_I` turns the imaginary-axis values into `charFun`, and
  `MeasureTheory.Measure.ext_of_charFun` concludes.

The strip-propagation core of `charFun_eq_of_forall_integral_pow_eq` adapts Mathlib's
`ProbabilityTheory.eqOn_complexMGF_of_mgf'` (`Mathlib/Probability/Moments/ComplexMGF.lean`): it
reuses the same analyticity strip and the same
`convex_integrableExpSet.interior.…linear_preimage Complex.reLm |>.isPreconnected`
identity-principle idiom.  That file's `## TODO` note ("once we know that equal `mgf` implies equal
distributions …")
records the determinacy fact as an open gap in Mathlib; the results here complete it for finite
measures via the polynomial-moment route.

## Main declarations

* `TauCeti.charFun_eq_of_forall_integral_pow_eq`: matching moments (and finite exponential moments
  near `0`) give equal characteristic functions.
* `TauCeti.Measure.ext_of_forall_integral_pow_eq`: matching moments determine a finite measure on
  `ℝ`.
* `TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp`: the same conclusion from
  the roadmap's exponential-moment hypothesis `∃ a > 0, Integrable (fun x => exp (a * |x|)) μ`,
  which already puts `0` in the interior of the integrability strip.  This is the form the
  completeness argument consumes: the hypothesis holds for Gaussian decay and automatically for
  compactly supported measures.
-/


namespace TauCeti

open MeasureTheory ProbabilityTheory Complex Filter
open scoped Topology

variable {μ ν : Measure ℝ}

end TauCeti
end

/- TauCeti.Probability.Moments.LaplaceDeterminacy -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




/-!
# A finite measure on `ℝ≥0` is determined by its Laplace transform

## Main results

* `TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq` — the sharp form: the transform's
  values at the natural numbers already determine the measure.
* `TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq` — the convenience form, hypothesis at
  every nonnegative real.

## Implementation

The substitution `y = e^{-x}` converts the Laplace transform into a moment sequence: at a natural
argument `n`, `∫ e^{-n x} dμ = ∫ yⁿ d(μ.map (x ↦ e^{-x}))`. So matching Laplace transforms give
pushforwards with matching moments, and the pushforwards are moment-determinate because they are
carried by `(0, 1]` — bounded support makes the exponential-moment hypothesis of
`Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp` automatic. Finally `x ↦ e^{-x}` is
injective and measurable between standard Borel spaces, hence a measurable embedding by
Lusin–Souslin, and `MeasurableEmbedding.map_injective` recovers `μ = ν` from the equal pushforwards.

Only the transform's values at *natural* arguments are used, which is why the primary statement
quantifies over `ℕ`; the real-argument form is a one-line corollary for callers that have it.

This is the uniqueness half of the Bernstein milestone in
`TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B. The existence half is a separate,
independent development, and the two are combined in the Hausdorff--Bernstein--Widder theorem
(`TauCeti.hausdorff_bernstein_widder_existsUnique` in
`Analysis/CompletelyMonotone/Bernstein/HausdorffBernsteinWidder.lean`).
Nothing here mentions complete monotonicity — the statement is about two arbitrary
finite measures — which is why it lives beside the other determinacy results rather than under
`Analysis/CompletelyMonotone/`.
-/



open MeasureTheory Set Filter
open scoped NNReal

namespace TauCeti

/-- The substitution `x ↦ e^{-x}`, which turns Laplace transforms into moments. -/
private def expNeg (x : ℝ≥0) : ℝ := Real.exp (-(x : ℝ))

@[simp]
private theorem expNeg_apply (x : ℝ≥0) : expNeg x = Real.exp (-(x : ℝ)) := rfl

end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Laplace.Representation -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




-- Non-public: dominated convergence and the `mgf` derivative and analyticity calculus, all
-- consumed inside proofs only (the latter through the bridge `laplaceTransform_eq_mgf`).


-- Non-public: `Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq` supplies the
-- Laplace-determinacy step in the uniqueness proof.


/-!
# Laplace representations for completely monotone functions

This file contains the Laplace-transform side of the finite-measure
Hausdorff--Bernstein--Widder theorem on `ℝ≥0`: helper lemmas for finite-measure Laplace
transforms and the predicate that a finite measure represents a function by its Laplace transform.

## Main declarations

* `TauCeti.laplaceTransform`: the Laplace transform of a measure on `ℝ≥0`, with its algebraic
  API and the bridge `TauCeti.laplaceTransform_eq_mgf` to Mathlib's moment-generating function.
* `TauCeti.RepresentsLaplace`: the predicate that a finite measure represents a function by its
  Laplace transform on `[0, ∞)`, with `congr`/`add`/`smul`/`unique` API.
* `TauCeti.isCompletelyMonotoneOnIci_laplaceTransform`,
  `TauCeti.isCompletelyMonotone_laplaceTransform_of_moments`: the easy direction of the
  representation theorem, in the closed-half-line and all-moments forms.
* `TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq`: finite measures are determined
  by their Laplace transforms at the natural numbers.

## References

The finite-measure representation is the Hausdorff--Bernstein--Widder theorem, after
S. Bernstein (1928) and D. V. Widder, *The Laplace Transform*, Chapter IV; see also
R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions* (de Gruyter, 2nd ed. 2012),
Theorem 1.4. This file provides the Laplace-transform API used by the representation theorem.

* Roadmap: `TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B (Bernstein theorem
  milestone).
-/


open MeasureTheory ProbabilityTheory Set Filter
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Pointwise Topology

namespace TauCeti

/-! ## Laplace transforms of finite measures on `ℝ≥0` -/

/-- The Laplace transform of a measure on `ℝ≥0`, evaluated at a real parameter `t`.

The theorem statements in this file use the transform only for `0 ≤ t`; for negative `t`, the
Bochner integral is still a total Lean term, but may be the default value when the integrand is not
integrable. -/
noncomputable def laplaceTransform (μ : Measure ℝ≥0) (t : ℝ) : ℝ :=
  ∫ x, Real.exp (-(t * (x : ℝ))) ∂μ




/-- The Laplace transform is the moment-generating function of the coordinate negation
`p ↦ -p` on `ℝ≥0`. This bridge lets the transform consume Mathlib's `mgf` calculus. -/
lemma laplaceTransform_eq_mgf (μ : Measure ℝ≥0) :
    laplaceTransform μ = mgf (fun p : ℝ≥0 => -(p : ℝ)) μ := by
  ext t
  simp only [laplaceTransform, mgf, mul_neg]

/-- The value of the Laplace transform at the parameter `0` is the total mass (under the
total Bochner-integral convention both sides are `0` for an infinite measure). -/
@[simp]
lemma laplaceTransform_zero (μ : Measure ℝ≥0) :
    laplaceTransform μ 0 = μ.real univ := by
  rw [laplaceTransform_eq_mgf, mgf_zero']

/-- The Laplace transform of the zero measure vanishes identically. -/
@[simp]
lemma laplaceTransform_zero_measure (t : ℝ) :
    laplaceTransform (0 : Measure ℝ≥0) t = 0 := by
  simp [laplaceTransform_eq_mgf, mgf_zero_measure]

/-- Additivity of the Laplace transform in the measure, wherever the kernel is integrable
against both summands. -/
lemma laplaceTransform_add_measure (μ ν : Measure ℝ≥0) {t : ℝ}
    (hμ : Integrable (fun p : ℝ≥0 => Real.exp (-(t * (p : ℝ)))) μ)
    (hν : Integrable (fun p : ℝ≥0 => Real.exp (-(t * (p : ℝ)))) ν) :
    laplaceTransform (μ + ν) t = laplaceTransform μ t + laplaceTransform ν t := by
  simp only [laplaceTransform_eq_mgf]
  exact mgf_add_measure (by simpa [integrableExpSet, mul_neg] using hμ)
    (by simpa [integrableExpSet, mul_neg] using hν)

/-- The Laplace transform of the Dirac mass at `x₀` is the exponential kernel `exp (-(t · x₀))`;
the point masses are the building blocks of the representing mixtures. -/
@[simp]
lemma laplaceTransform_dirac (x₀ : ℝ≥0) (t : ℝ) :
    laplaceTransform (Measure.dirac x₀) t = Real.exp (-(t * (x₀ : ℝ))) := by
  rw [laplaceTransform_eq_mgf, mgf_dirac', mul_neg]

/-! ## Easy direction: finite measures give completely monotone Laplace transforms -/

/-! ## Representation predicate -/

/-- A finite measure represents a function by its Laplace transform on the nonnegative
half-line. -/
def RepresentsLaplace (μ : Measure ℝ≥0) (f : ℝ → ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ t : ℝ, 0 ≤ t → f t = laplaceTransform μ t


namespace RepresentsLaplace

variable {f : ℝ → ℝ} {μ : Measure ℝ≥0}

/-- A representing measure is finite. -/
lemma isFiniteMeasure (h : RepresentsLaplace μ f) : IsFiniteMeasure μ := h.1

/-- A representing measure has the advertised Laplace-transform values on `[0, ∞)`. -/
lemma eq_laplaceTransform (h : RepresentsLaplace μ f) {t : ℝ} (ht : 0 ≤ t) :
    f t = laplaceTransform μ t :=
  h.2 t ht

/-- A representation transports along agreement on the nonnegative half-line: the predicate
constrains `f` only there. -/
protected lemma congr {g : ℝ → ℝ} (hf : RepresentsLaplace μ f) (h : EqOn g f (Ici 0)) :
    RepresentsLaplace μ g :=
  ⟨hf.isFiniteMeasure, fun _ ht => (h (mem_Ici.mpr ht)).trans (hf.eq_laplaceTransform ht)⟩

/-- The sum of two representing measures represents the sum of the functions. -/
protected lemma add {f g : ℝ → ℝ} {μ ν : Measure ℝ≥0}
    (hf : RepresentsLaplace μ f) (hg : RepresentsLaplace ν g) :
    RepresentsLaplace (μ + ν) (f + g) := by
  have := hf.isFiniteMeasure
  have := hg.isFiniteMeasure
  refine ⟨inferInstance, fun t ht => ?_⟩
  rw [Pi.add_apply, hf.eq_laplaceTransform ht, hg.eq_laplaceTransform ht,
    laplaceTransform_add_measure μ ν (integrable_exp_neg_mul μ ht) (integrable_exp_neg_mul ν ht)]

end RepresentsLaplace

/-! ## Uniqueness: finite measures are determined by their Laplace transforms -/

end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Closure -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




/-!
# Closure of completely monotone functions under products and differentiation

This file extends the basic API of `TauCeti.IsCompletelyMonotone` (sums and nonnegative scalar
multiples, in `TauCeti.Analysis.CompletelyMonotone.Basic`) with two further closure properties
called for by the `OneParameterSemigroups` roadmap:

* the **product** of two completely monotone functions is completely monotone, hence so is any
  finite product and any natural power;
* if `f` is completely monotone then so is `t ↦ -f'(t)`, the **negated derivative**.

Both are elementary consequences of the sign-alternation definition. For the product, the
Leibniz rule expands `(-1)ⁿ (fg)⁽ⁿ⁾` as a nonnegative combination
`∑ₖ (n choose k) · [(-1)ᵏ f⁽ᵏ⁾] · [(-1)ⁿ⁻ᵏ g⁽ⁿ⁻ᵏ⁾]` of products of the (nonnegative) alternating
derivatives of `f` and `g`. For the negated derivative, the `(n+1)`-st alternating derivative of
`f` is the `n`-th alternating derivative of `-f'`. Mathlib has the analogous closure lemmas for
`AbsolutelyMonotoneOn` only up to sums and scalar multiples (`AbsolutelyMonotoneOn.add`,
`AbsolutelyMonotoneOn.smul`), so the multiplicative and differential closure built here is new.

These workhorses combine with the prototypes `t ↦ e^{-x t}` to manufacture completely monotone
functions: e.g. any finite sum `∑ⱼ cⱼ e^{-xⱼ t}` with `cⱼ, xⱼ ≥ 0`, or a product like
`t ↦ e^{-x t} / (1 + t)`-style mixtures once their factors are known completely monotone. The
negated-derivative closure is the first step towards the completely-monotone ↔ Bernstein-function
correspondence (a Bernstein function is a nonnegative function whose derivative is completely
monotone).

## Main declarations

* `TauCeti.IsCompletelyMonotone.mul`: completely monotone functions are closed under pointwise
  multiplication.
* `TauCeti.IsCompletelyMonotone.prod`: closure under finite products.
* `TauCeti.IsCompletelyMonotone.pow`: closure under natural powers.
* `TauCeti.IsCompletelyMonotone.neg_one_pow_mul_iteratedDerivWithin`: every alternating
  iterated derivative of a completely monotone function is completely monotone.
* `TauCeti.IsCompletelyMonotone.neg_derivWithin`: the negated derivative within `[0, ∞)` of a
  completely monotone function is completely monotone.

## References

* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*
  (de Gruyter, 2nd ed. 2012).
-/


open Set
open scoped ContDiff

namespace TauCeti

namespace IsCompletelyMonotone

variable {f g : ℝ → ℝ}

/-- Completely monotone functions are closed under pointwise multiplication. -/
theorem mul (hf : IsCompletelyMonotone f) (hg : IsCompletelyMonotone g) :
    IsCompletelyMonotone (f * g) := by
  refine ⟨hf.contDiffOn.mul hg.contDiffOn, fun n t ht => ?_⟩
  have hmem : t ∈ Ici (0 : ℝ) := mem_Ici.mpr ht
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hfn : ContDiffWithinAt ℝ n f (Ici 0) t :=
    (hf.contDiffOn.contDiffWithinAt hmem).of_le (by exact_mod_cast le_top)
  have hgn : ContDiffWithinAt ℝ n g (Ici 0) t :=
    (hg.contDiffOn.contDiffWithinAt hmem).of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_mul hmem hu hfn hgn, Finset.mul_sum]
  refine Finset.sum_nonneg fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e1 := hf.neg_one_pow_mul_iteratedDerivWithin_nonneg i ht
  have e2 := hg.neg_one_pow_mul_iteratedDerivWithin_nonneg (n - i) ht
  have hsign : ((-1 : ℝ)) ^ n = (-1) ^ i * (-1) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hin]
  have key : (-1 : ℝ) ^ n * ((n.choose i : ℝ) * iteratedDerivWithin i f (Ici 0) t
        * iteratedDerivWithin (n - i) g (Ici 0) t)
      = (n.choose i : ℝ) * ((-1) ^ i * iteratedDerivWithin i f (Ici 0) t)
        * ((-1) ^ (n - i) * iteratedDerivWithin (n - i) g (Ici 0) t) := by
    rw [hsign]; ring
  rw [key]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) e1) e2

/-- Completely monotone functions are closed under taking natural powers. -/
theorem pow (hf : IsCompletelyMonotone f) (k : ℕ) : IsCompletelyMonotone (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isCompletelyMonotone_const zero_le_one
  | succ k ih => rw [pow_succ]; exact ih.mul hf



end IsCompletelyMonotone

end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Integral -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






/-!
# Integral lemmas for completely monotone functions

Taylor-remainder sign bounds and finite- and improper-integral facts about completely monotone
functions.

These extend the object API in `CompletelyMonotone/Basic.lean` with the sign of the Taylor
integral remainder, the finite-interval integral-of-`(-f')` identity, and improper-integral facts
for the first derivative within `[0, ∞)`.

## Main declarations

* `TauCeti.IsCompletelyMonotone.neg_one_pow_mul_taylor_remainder_nonneg`: the Taylor integral
  remainder has sign `(-1)ⁿ`.
* `TauCeti.IsCompletelyMonotone.continuousOn_iteratedDerivWithin_uIcc`: every iterated derivative
  within `[0, ∞)` is continuous on a compact interval `[x, T] ⊆ [0, ∞)`.
* `TauCeti.IsCompletelyMonotone.integral_neg_iteratedDerivWithin_one_Ici_eq_sub`: on a compact
  interval in `[0, ∞)`, the integral of `-f'` is the endpoint drop `f x - f T`.
* `TauCeti.IsCompletelyMonotone.neg_iteratedDerivWithin_one_integrableOn`,
  `TauCeti.IsCompletelyMonotone.integral_Ioi_neg_iteratedDerivWithin_one`: integrability and the
  improper integral of `-f'` on `(0, ∞)`, represented as `iteratedDerivWithin 1`.
* `TauCeti.IsCompletelyMonotone.integral_Ioi_neg_iteratedDerivWithin_one_of_nonneg`: the same
  improper integral from an arbitrary nonnegative endpoint, `∫ₓ^∞ (-f') = f x - L`.

## References

* Roadmap: `TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B (Bernstein theorem
  milestone).

* D. V. Widder, *The Laplace Transform* (Princeton, 1941), Ch. IV.
* D. Chafaï, *Aspects of the Bernstein theorem* (2013).
-/


open MeasureTheory Set intervalIntegral Filter
open scoped ContDiff Topology

namespace TauCeti

variable {f : ℝ → ℝ}



namespace IsCompletelyMonotone

end IsCompletelyMonotone

/-! ## Smoothness-index helpers -/





end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Bernstein.Measures -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





-- Non-public: the bundled Laplace kernel and its integrability.


/-!
# Approximating measures for Bernstein's theorem

The Chafaï-style approximating measures for the **non-constant part** of a completely monotone
function in Bernstein's theorem. For a completely monotone `f` with `L = lim_{t→∞} f t`, the
densities `ρ_n(t) = (-1)ⁿ/(n-1)! · tⁿ⁻¹ · f⁽ⁿ⁾(t)` are nonnegative on `[0, ∞)`, the positive
support used by `chafaiMeasure`; they define finite measures whose total mass is bounded by
`f(0) - f(∞) = f(0) - L`, and after the rescaling `t ↦ (n-1)/t` give measures `chafaiRescaled f n`
on `ℝ≥0` whose Laplace kernels `(1 - xp/(n-1))₊ⁿ⁻¹` converge to `e^{-xp}`. These feed the Prokhorov
tightness argument and, in the limit, represent `f - L` (mass `f(0) - L`), i.e. the non-constant
part; the **full** Bernstein representing measure adds the atom `L · δ₀` at `0` (the constant `L =
∫ e^{-tx} d(L·δ₀)`). That final assembly — recovering `f` itself, not merely `f - L` — is performed
downstream in the Bernstein-theorem file, not here. This file supplies only the approximating
infrastructure.

These build on the `IsCompletelyMonotone` API in `CompletelyMonotone/Basic.lean` and
`CompletelyMonotone/Integral.lean`.

## Main declarations

* `TauCeti.chafaiDensity`, `TauCeti.chafaiMeasure`: the approximating densities and measures.
* `TauCeti.bernsteinKernel`, `TauCeti.continuous_bernsteinKernel`,
  `TauCeti.bernsteinKernel_nonneg`, `TauCeti.bernsteinKernel_le_one`,
  `TauCeti.bernsteinKernelBoundedContinuous`,
  `TauCeti.bernsteinKernelBoundedContinuous_apply`, `TauCeti.integrable_bernsteinKernel`,
  `TauCeti.bernsteinKernel_tendsto`: the rescaled Laplace kernel, its bundled
  bounded-continuous `p`-dependence on the nonnegative half-line, and its pointwise limit
  `e^{-xp}` (bundled as `TauCeti.laplaceKernelBoundedContinuous` in
  `CompletelyMonotone/Laplace/Kernel.lean`).
* `TauCeti.integral_exp_neg_mul_add_smul_dirac_zero`: adjoining an atom `c • δ₀` adds exactly
  `c` to the transform, the kernel being `1` at `0`.
* `TauCeti.chafaiRescaled`, `TauCeti.chafaiRescaled_mass_eq`: the `ℝ≥0`-valued pushed-forward
  measures and mass preservation.
* `TauCeti.chafaiRescaled_integral_bernsteinKernel`,
  `TauCeti.chafaiRescaled_integral_bernsteinKernelBoundedContinuous`,
  `TauCeti.ae_nonneg_bernsteinKernel_chafaiRescaled`: characteristic lemmas pairing the
  rescaled Chafaï measures with the Bernstein kernel without unfolding either definition.
* `TauCeti.chafaiMeasure_finite_mass`, `TauCeti.chafaiRescaled_finite_mass`: finiteness and the
  total-mass bound `≤ f(0) - L`.
* `TauCeti.chafaiRescaled_prokhorov_mass_bound`,
  `TauCeti.chafaiRescaled_tendsto_laplace_integral_of_weak`: Prokhorov-ready mass bounds and
  the Laplace test-function specialization of weak convergence for the rescaled measures.
* `TauCeti.chafaiRescaled_lintegral_coe_le`: first-moment / coe-lintegral bound.
* `TauCeti.chafaiRescaled_integral_bernsteinKernel_eq_sub_tendsto_atTop`: Chafaï
  reconstruction identity `f x - L = ∫ bernsteinKernel ∂chafaiRescaled`.
* `TauCeti.integral_bernsteinKernel_sub_laplaceKernel_tendsto_zero_of_mass_bound`:
  Bernstein-kernel to Laplace-kernel error tends to `0`.

## References

* Roadmap: `TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B (Bernstein theorem milestone).

* D. Chafaï, *Aspects of the Bernstein theorem* (2013).
* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions* (de Gruyter, 2nd ed. 2012), Ch. 1.
-/


open MeasureTheory Set intervalIntegral Filter
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace TauCeti

variable {f : ℝ → ℝ}

/-! ## Smoothness-index helpers -/



/-! ## Measure construction for Bernstein -/

/-- The density `ρ_n(t) = (-1)ⁿ/(n-1)! · tⁿ⁻¹ · f⁽ⁿ⁾(t)` for nonzero `n`, used for the `n`-th
approximating measure in the Bernstein proof (Chafaï 2013). By convention the `n = 0` branch
returns `0`. -/
noncomputable def chafaiDensity (f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if n = 0 then 0
  else (-1 : ℝ) ^ n / (Nat.factorial (n - 1) : ℝ) *
    t ^ (n - 1) * iteratedDerivWithin n f (Ici 0) t

/-- `chafaiDensity f 0 = 0`. -/
@[simp] lemma chafaiDensity_zero (f : ℝ → ℝ) (t : ℝ) : chafaiDensity f 0 t = 0 := by
  rw [chafaiDensity, if_pos rfl]

/-- The defining formula for `chafaiDensity` at a nonzero order. -/
@[simp]
lemma chafaiDensity_of_ne_zero {n : ℕ} (hn : n ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    chafaiDensity f n t = (-1 : ℝ) ^ n / (Nat.factorial (n - 1) : ℝ) *
      t ^ (n - 1) * iteratedDerivWithin n f (Ici 0) t := by
  rw [chafaiDensity, if_neg hn]


/-- The `n`-th Chafaï approximating measure `σ_n` for the Bernstein representation, with density
`ρ_n` on
`(0, ∞)`. -/
noncomputable def chafaiMeasure (f : ℝ → ℝ) (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (chafaiDensity f n t))

/-- `chafaiMeasure` as a `withDensity`, exposed as a lemma rather than an unfoldable body. -/
lemma chafaiMeasure_eq_withDensity (f : ℝ → ℝ) (n : ℕ) :
    chafaiMeasure f n =
      (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (chafaiDensity f n t)) := by
  rw [chafaiMeasure]

/-- The mass `chafaiMeasure f n` assigns to a measurable set, as a set lintegral of the density. -/
@[simp]
lemma chafaiMeasure_apply (f : ℝ → ℝ) (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    chafaiMeasure f n s =
      ∫⁻ t in s, ENNReal.ofReal (chafaiDensity f n t) ∂(volume.restrict (Ioi 0)) := by
  rw [chafaiMeasure, withDensity_apply _ hs]




/-! ## Rescaled measures and Prokhorov extraction -/

/-- The Bernstein kernel `φ_n(x,p) = max(1 - xp/(n-1), 0)ⁿ⁻¹` for `n ≥ 2`. After the change of
variable `p = (n-1)/t`, the Taylor integral kernel on `[0, T]` becomes `φ_n(x, p)`, which
converges pointwise to `e^{-xp}` as `n → ∞` (the classical `(1-x/n)ⁿ → e^{-x}` limit). -/
noncomputable def bernsteinKernel (n : ℕ) (x p : ℝ) : ℝ :=
  if n ≤ 1 then 0 else (max (1 - x * p / (↑(n - 1) : ℝ)) 0) ^ (n - 1)

/-- The Bernstein kernel vanishes for `n ≤ 1`. -/
@[simp] lemma bernsteinKernel_of_le_one {n : ℕ} (hn : n ≤ 1) (x p : ℝ) :
    bernsteinKernel n x p = 0 := by
  rw [bernsteinKernel, if_pos hn]

/-- The defining formula for the Bernstein kernel at `2 ≤ n`. -/
@[simp]
lemma bernsteinKernel_of_two_le {n : ℕ} (hn : 2 ≤ n) (x p : ℝ) :
    bernsteinKernel n x p = (max (1 - x * p / (↑(n - 1) : ℝ)) 0) ^ (n - 1) := by
  have hnle : ¬ n ≤ 1 := by omega
  rw [bernsteinKernel, if_neg hnle]

/-- The Bernstein kernel is continuous in `p` for fixed `n` and `x`. -/
lemma continuous_bernsteinKernel (n : ℕ) (x : ℝ) : Continuous (bernsteinKernel n x) := by
  unfold bernsteinKernel
  split_ifs <;> fun_prop

/-- The Bernstein kernel is nonnegative. -/
@[simp] lemma bernsteinKernel_nonneg (n : ℕ) (x p : ℝ) : 0 ≤ bernsteinKernel n x p := by
  rw [bernsteinKernel]; split_ifs <;> positivity

/-- On the nonnegative half-plane, the Bernstein kernel is bounded above by `1`. -/
lemma bernsteinKernel_le_one {n : ℕ} {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    bernsteinKernel n x p ≤ 1 := by
  rw [bernsteinKernel]
  split_ifs with hn
  · norm_num
  · have hn_pos : (0 : ℝ) < (↑(n - 1) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio_nonneg : 0 ≤ x * p / (↑(n - 1) : ℝ) :=
      div_nonneg (mul_nonneg hx hp) hn_pos.le
    have hbase_nonneg : 0 ≤ max (1 - x * p / (↑(n - 1) : ℝ)) 0 := le_max_right _ _
    have hbase_le_one : max (1 - x * p / (↑(n - 1) : ℝ)) 0 ≤ 1 := by
      exact max_le (by linarith) zero_le_one
    exact pow_le_one₀ hbase_nonneg hbase_le_one

/-- The Bernstein kernel as a bundled bounded continuous test function of the nonnegative
variable `p`, for fixed `n` and nonnegative `x`. -/
noncomputable def bernsteinKernelBoundedContinuous (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ℝ≥0 →ᵇ ℝ where
  toFun := fun p => bernsteinKernel n x (p : ℝ)
  continuous_toFun := (continuous_bernsteinKernel n x).comp continuous_subtype_val
  map_bounded' :=
    ⟨1, fun p q => by
      rw [Real.dist_eq]
      have hp0 : 0 ≤ bernsteinKernel n x (p : ℝ) := bernsteinKernel_nonneg n x (p : ℝ)
      have hp1 : bernsteinKernel n x (p : ℝ) ≤ 1 := bernsteinKernel_le_one hx p.2
      have hq0 : 0 ≤ bernsteinKernel n x (q : ℝ) := bernsteinKernel_nonneg n x (q : ℝ)
      have hq1 : bernsteinKernel n x (q : ℝ) ≤ 1 := bernsteinKernel_le_one hx q.2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩

/-- The bundled Bernstein kernel evaluates to the unbundled kernel on `ℝ≥0`. -/
@[simp]
lemma bernsteinKernelBoundedContinuous_apply (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (p : ℝ≥0) :
    bernsteinKernelBoundedContinuous n hx p = bernsteinKernel n x (p : ℝ) := by
  rw [bernsteinKernelBoundedContinuous]; rfl


/-- **An atom at `0` shifts the Laplace transform by its mass.** The kernel takes the value `1` at
`p = 0`, so adjoining `c • δ₀` to a finite measure adds exactly `c`. -/
@[simp]
lemma integral_exp_neg_mul_add_smul_dirac_zero (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (c : ℝ≥0)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ p : ℝ≥0, Real.exp (-(x * (p : ℝ))) ∂(μ + c • Measure.dirac (0 : ℝ≥0))
      = (∫ p : ℝ≥0, Real.exp (-(x * (p : ℝ))) ∂μ) + c := by
  rw [integral_add_measure (integrable_exp_neg_mul μ hx)
      (integrable_exp_neg_mul (c • Measure.dirac (0 : ℝ≥0)) hx),
    integral_smul_nnreal_measure, integral_dirac]
  simp [NNReal.smul_def]


/-- The rescaling map `t ↦ max ((n-1)/t) 0`, valued in `ℝ≥0`. -/
noncomputable def chafaiRescaling (n : ℕ) (t : ℝ) : ℝ≥0 :=
  Real.toNNReal (((n : ℝ) - 1) / t)

/-- The rescaling map `t ↦ max ((n-1)/t) 0`, valued in `ℝ≥0`, is measurable. -/
lemma measurable_chafaiRescaling (n : ℕ) :
    Measurable (chafaiRescaling n) :=
  continuous_real_toNNReal.measurable.comp (measurable_const.div measurable_id)

/-- On the positive part of the source, the `ℝ≥0` rescaling coerces back to `(n-1)/t`. -/
@[simp]
lemma chafaiRescaling_coe_of_pos {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (chafaiRescaling n t : ℝ) = ((n : ℝ) - 1) / t := by
  have hnum : 0 ≤ (n : ℝ) - 1 := by
    exact sub_nonneg.mpr (by exact_mod_cast hn)
  have hnonneg : 0 ≤ ((n : ℝ) - 1) / t := div_nonneg hnum ht.le
  simp [chafaiRescaling, Real.coe_toNNReal', max_eq_left hnonneg]

/-- The rescaled measure `σ̃_n`: pushforward of `chafaiMeasure f n` under the `ℝ≥0` rescaling. -/
noncomputable def chafaiRescaled (f : ℝ → ℝ) (n : ℕ) : Measure ℝ≥0 :=
  Measure.map (chafaiRescaling n) (chafaiMeasure f n)

/-- `chafaiRescaled` as a pushforward, exposed as a lemma rather than an unfoldable body. -/
lemma chafaiRescaled_eq_map (f : ℝ → ℝ) (n : ℕ) :
    chafaiRescaled f n = Measure.map (chafaiRescaling n) (chafaiMeasure f n) := by
  rw [chafaiRescaled]

/-- The mass `chafaiRescaled f n` assigns to a measurable set, as the pushforward formula. -/
@[simp]
lemma chafaiRescaled_apply (f : ℝ → ℝ) (n : ℕ) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    chafaiRescaled f n s = chafaiMeasure f n ((chafaiRescaling n) ⁻¹' s) := by
  rw [chafaiRescaled, Measure.map_apply (measurable_chafaiRescaling n) hs]

/-- Integrating against `chafaiRescaled f n` is integrating the pullback along the Chafaï
rescaling against `chafaiMeasure f n`. -/
lemma chafaiRescaled_integral (f : ℝ → ℝ) (n : ℕ) {g : ℝ≥0 → ℝ}
    (hg : AEStronglyMeasurable g (chafaiRescaled f n)) :
    ∫ x, g x ∂(chafaiRescaled f n) =
      ∫ t, g (chafaiRescaling n t) ∂(chafaiMeasure f n) := by
  rw [chafaiRescaled_eq_map] at hg ⊢
  exact MeasureTheory.integral_map (measurable_chafaiRescaling n).aemeasurable hg


/-- The Bernstein kernel is nonnegative almost everywhere against every rescaled Chafaï measure.
This is the public positivity lemma consumers need before using monotone or positivity facts for
the kernel pairing. -/
@[simp]
lemma ae_nonneg_bernsteinKernel_chafaiRescaled (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ᵐ[chafaiRescaled f n] fun p : ℝ≥0 => bernsteinKernel n x (p : ℝ) := by
  exact Filter.Eventually.of_forall fun p => bernsteinKernel_nonneg n x (p : ℝ)

/-- Characteristic pairing of the rescaled Chafaï measure with the Bernstein kernel: integrating
`p ↦ φ_n(x,p)` against `chafaiRescaled f n` is the same as integrating its Chafaï-rescaling
pullback against the original Chafaï measure. -/
@[simp]
lemma chafaiRescaled_integral_bernsteinKernel (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ∫ p, bernsteinKernel n x (p : ℝ) ∂(chafaiRescaled f n) =
      ∫ t, bernsteinKernel n x (chafaiRescaling n t : ℝ) ∂(chafaiMeasure f n) := by
  exact chafaiRescaled_integral f n
    (((continuous_bernsteinKernel n x).comp continuous_subtype_val).measurable.aestronglyMeasurable)








/-- The public `n = 0` convention for Chafaï measures: the zeroth approximating measure is
zero. -/
@[simp]
lemma chafaiMeasure_zero (f : ℝ → ℝ) : chafaiMeasure f 0 = 0 := by
  rw [chafaiMeasure_eq_withDensity]
  ext s hs
  rw [withDensity_apply _ hs]
  simp

/-- The rescaled Chafaï measure on the target type `ℝ≥0` shares the `n = 0` zero convention:
`chafaiRescaled f 0 = 0`, as the pushforward of the zero measure. -/
@[simp]
lemma chafaiRescaled_zero (f : ℝ → ℝ) : chafaiRescaled f 0 = 0 := by
  rw [chafaiRescaled_eq_map, chafaiMeasure_zero, Measure.map_zero]











/-! ## Chafaï reconstruction and Bernstein-to-Laplace replacement -/






















end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Bernstein.Tightness -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






/-!
# Tightness of the Chafaï approximating measures

This file proves the tightness input for the Prokhorov extraction step in Bernstein's theorem.
For a completely monotone function `f`, the rescaled Chafaï measures have uniformly bounded
first moment:

`∫⁻ p, p ∂(chafaiRescaled f n) ≤ -f'(0)`.

Markov's inequality therefore bounds their mass outside `[0, R]` by `-f'(0) / R`, uniformly in
`n`. Since the intervals `[0, R]` are compact in `ℝ≥0`, this proves that the whole family is
tight.

## Main declarations

* `TauCeti.chafaiRescaled_measure_Ioi_le`: the uniform first-moment tail bound.
* `TauCeti.isTightMeasureSet_range_chafaiRescaled`: the rescaled Chafaï measures form a tight
  family.

## References

* Roadmap: `TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B, Bernstein's theorem
  milestone (“measure extraction via Prokhorov tightness”).
* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*
  (de Gruyter, 2nd ed. 2012), Ch. 1.
* D. Chafaï, *Aspects of the Bernstein theorem* (2013).
-/


open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {f : ℝ → ℝ}



end TauCeti
end

/- TauCeti.MeasureTheory.Measure.Prokhorov -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




/-!
# Weak cluster limits of tight finite measures

This file contains a generic finite-measure extraction lemma based on Mathlib's Prokhorov
compactness theorem for finite measures. It has no real-line support condition and no
normalization step: tightness and a uniform mass bound place the sequence in a compact set of
`FiniteMeasure`s, and compactness gives a weak cluster limit.

## Main declarations

* `TauCeti.finite_measure_cluster_limit`: a tight, mass-bounded sequence of finite measures has a
  weak cluster limit along an ultrafilter below `atTop`.
* `TauCeti.finite_measure_subseq_limit`: the corresponding subsequence form when the weak topology
  on `FiniteMeasure α` is first-countable.

## References

* Roadmap: `TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B (Bernstein theorem milestone).
-/


open MeasureTheory Set Filter Topology
open scoped NNReal Topology

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
  [T2Space α] [BorelSpace α]



end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Bernstein.Theorem -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


-- Non-public: the Chafaï approximating measures, their tightness, and the Prokhorov extraction are
-- used only inside the proof; the statement mentions none of them.



/-!
# Bernstein's theorem: existence of a representing measure

A completely monotone function on `[0, ∞)` is the Laplace transform of a finite positive measure
on `ℝ≥0`.

## Main results

* `TauCeti.exists_representsLaplace_of_isCompletelyMonotone`

## Scope

This is the **existence** half of the Bernstein milestone in
`TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B. Uniqueness of the representing measure
is `TauCeti.RepresentsLaplace.unique`, the converse direction is
`TauCeti.isCompletelyMonotoneOnIci_laplaceTransform`, and all three combine in
`Bernstein/HausdorffBernsteinWidder.lean` as `TauCeti.hausdorff_bernstein_widder` and
`TauCeti.hausdorff_bernstein_widder_existsUnique`.

Finiteness of the representing measure is not an extra hypothesis but a consequence of complete
monotonicity on the *closed* half-line: `IsCompletelyMonotone` builds in `Set.Ici 0`, so `f` takes a
real value at `0`, and the representing measure has total mass `f 0`. On the open half-line alone
the value at `0` need not exist and the representing measure can be infinite — `1/t` is completely
monotone on `(0, ∞)` with representing measure Lebesgue.

## Implementation

`Bernstein/Measures.lean` supplies the Chafaï approximating measures `chafaiRescaled f n` on `ℝ≥0`
and the reconstruction identity `f x - L = ∫ bernsteinKernel n x ∂(chafaiRescaled f n)`, where
`L = lim_{t→∞} f t`. Those measures are uniformly mass-bounded and, by `Bernstein/Tightness.lean`,
tight. The three remaining steps are:

1. extract a weak limit `μ₀` from tightness;
2. pass the reconstruction identity to that limit, replacing the Bernstein kernel by `e^{-xp}`,
   which represents the non-constant part `f - L`;
3. add the atom `L • δ₀`, whose Laplace transform is the constant `L`, to represent `f` itself.

Step 1 uses `finite_measure_cluster_limit` rather than its subsequence form
`finite_measure_subseq_limit`: the latter needs `FirstCountableTopology (FiniteMeasure ℝ≥0)`, and
Mathlib's metrizability instances for spaces of measures are stated for `ProbabilityMeasure`, not
`FiniteMeasure`. No subsequence is actually required — every ingredient is a filter limit, so an
ultrafilter below `atTop` suffices, and being `NeBot` it still gives uniqueness of limits.

## References

* Roadmap: `TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B (Bernstein theorem milestone).

* D. Chafaï, *Aspects of the Bernstein theorem* (2013) — the approximating measures this proof
  passes to the limit.
* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions* (de Gruyter, 2nd ed. 2012), Ch. 1.
-/


open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Topology

namespace TauCeti

variable {f : ℝ → ℝ}



end TauCeti
end

/- TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder -/
noncomputable section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


-- Non-public: the metrizability class of the finite-set tightness lemmas.

-- Non-public: Bernstein's existence theorem supplies the representing measures of the shifts.

-- Non-public: `finite_measure_cluster_limit` extracts the weak cluster point.


/-!
# Hausdorff--Bernstein--Widder theorem

This file proves the finite-measure form of the Hausdorff--Bernstein--Widder theorem for
completely monotone functions on the closed half-line: a function is continuous on `[0, ∞)`
and completely monotone on `(0, ∞)` if and only if it is the Laplace transform of a (unique)
finite positive measure on `ℝ≥0`.

The hard direction applies Bernstein's existence theorem
(`TauCeti.exists_representsLaplace_of_isCompletelyMonotone`) to the
positive shifts `t ↦ f (t + a)`, which satisfy the strong `IsCompletelyMonotone` predicate,
and passes to a weak cluster point of the representing measures as `a ↓ 0`; the tightness of
that family is an elementary Laplace-kernel tail estimate. The easy direction and the
uniqueness both live in `Laplace/Representation.lean`.

## Main declarations

* `TauCeti.exists_representsLaplace_of_isCompletelyMonotoneOnIci`
* `TauCeti.hausdorff_bernstein_widder`, `TauCeti.hausdorff_bernstein_widder_existsUnique`

## References

The finite-measure representation is the Hausdorff--Bernstein--Widder theorem, after
S. Bernstein (1928) and D. V. Widder, *The Laplace Transform*, Chapter IV.

* Roadmap: `TauCetiRoadmap/OneParameterSemigroups/README.md`, Part B (Bernstein theorem
  milestone).
-/


open MeasureTheory Set Filter
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Topology

namespace TauCeti

/-! ## Hard direction: tightness of the shifted representing measures -/












/-! ## Headline theorem -/

end TauCeti
end


open MeasureTheory Filter Set
open scoped Topology NNReal BoundedContinuousFunction
end

section
open Real Filter MeasureTheory Set
open scoped ContDiff Topology NNReal
namespace Mo360993






end Mo360993
end

section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Mo360993Large






end Mo360993Large
end

section
namespace Mo360993Large
open Real Filter Set MeasureTheory
open scoped Topology







end Mo360993Large
end

section
namespace Mo360993Large
open Real Set Filter MeasureTheory
open scoped Topology







end Mo360993Large
end

section
namespace Mo360993Large
open Real Set Filter MeasureTheory
open scoped Topology









end Mo360993Large
end

section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/- Module Zeta23.GammaFacts.Series -/
section
noncomputable section

namespace Zeta23

namespace DigammaSeries

open Complex Filter Topology















end DigammaSeries
end Zeta23
end
end
end

section
namespace Mo360993Large
open Real Filter Set MeasureTheory Finset
open scoped Topology






end Mo360993Large
end

section
namespace Mo360993Large
open Real Set Filter MeasureTheory
open scoped Topology









end Mo360993Large
end

section
namespace Mo360993Large
open Real MeasureTheory Set Filter
open scoped Topology

end Mo360993Large
end

section
namespace Mo360993Large
open Real MeasureTheory Set Filter
open scoped Topology















end Mo360993Large
end

section
namespace Mo360993Large
open Real Set Filter MeasureTheory
open scoped Topology





end Mo360993Large
end

section
namespace Mo360993Large
open Real MeasureTheory Set Filter
open scoped Topology

end Mo360993Large
end

section
namespace Mo360993Large
open Real Set Filter MeasureTheory
open scoped Topology



end Mo360993Large

end
end

section
/-! Bound the four finite differences of the digamma series on intervals
[i/80,(i+1)/80]. The tail of the linear coefficient is bounded by a
telescoping reciprocal sum. All other omitted summands are nonnegative. -/

open Real Finset Filter Set
open scoped Topology
namespace Mo360993
def scale : ℕ := 1000000

def lower (x y : ℕ) : ℕ := scale * x / y

def upper (x y : ℕ) : ℕ := (scale * x + y - 1) / y

def coeffs (i : ℕ) : ℕ × ℕ × ℕ × ℕ := Id.run do
  let den := 80
  let j := i + 1
  let mut constant := 2 * scale - upper (58 * j) (100 * den)
  let mut penalty := upper (8 * j^2) (den^2 * 128)
  let mut quadratic := 0
  let mut cubic := 0
  for k in [:128] do
    let n := k + 1
    let v := den * n
    let m := (v + j) * (v + 3*j)
    let w := m * (v + 5*j)
    constant := constant + lower (i^2) (v * (v+j))
    penalty := penalty + upper (2*j*(4*v*j + 3*j^2)) (v*m)
    quadratic := quadratic + lower (4*i^2*v) w
    cubic := cubic + lower (8*i^3*v) (w*(v+7*j))
  return (constant, penalty - lower (2*57*i) (100*den), quadratic, cubic)












def aTerm {K : Type*} [Field K] (l u n : K) :=
  l^2/(n*(n+u))

def bTerm {K : Type*} [Field K] (u n : K) :=
  2*u*(1/n - n/((n+u)*(n+3*u)))

def cTerm {K : Type*} [Field K] (l u n : K) :=
  4*n*l^2/((n+u)*(n+3*u)*(n+5*u))

def dTerm {K : Type*} [Field K] (l u n : K) :=
  8*n*l^3/((n+u)*(n+3*u)*(n+5*u)*(n+7*u))

def capA {K : Type*} [Field K] (l u : K) := 2-58/100*u+
  ∑ k ∈ range 128, aTerm l u ((k : K)+1)
def capB {K : Type*} [Field K] (l u : K) := 8*u^2/128-2*57/100*l+
  ∑ k ∈ range 128, bTerm u ((k : K)+1)
def capC {K : Type*} [Field K] (l u : K) :=
  ∑ k ∈ range 128, cTerm l u ((k : K)+1)
def capD {K : Type*} [Field K] (l u : K) :=
  ∑ k ∈ range 128, dTerm l u ((k : K)+1)

def capsOK (i : ℕ) : Prop :=
  let l : ℚ := i/80
  let u : ℚ := (i+1)/80
  let (a,b,c,d) := coeffs i
  a ≤ capA l u*scale ∧ capB l u*scale ≤ b ∧ c ≤ capC l u*scale ∧ d ≤ capD l u*scale

instance (i : ℕ) : Decidable (capsOK i) := by unfold capsOK; dsimp only; infer_instance























end Mo360993

end

theorem OMA.solution : OMA.R_mo_360993_R1.H1 := Mo360993Full.small
