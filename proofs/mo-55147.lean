import OMAStatements.S_mo_55147

open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace D7Beta

lemma child_pdf (x u : ℝ) (hx : x ∈ Ioo 0 1) :
    betaPDFReal u (1-u) x = Real.sin (Real.pi*u) / (Real.pi*x) *
      Real.exp (Real.log (x/(1-x))*u) := by
  have hx1 : 0 < 1-x := sub_pos.mpr hx.2
  have hp : x^(u-1) * (1-x)^(-u) = Real.exp (Real.log (x/(1-x))*u) / x := by
    rw [Real.rpow_def_of_pos hx.1, Real.rpow_def_of_pos hx1, ← Real.exp_add]
    calc
      _ = Real.exp (Real.log (x/(1-x))*u - Real.log x) := by
        rw [Real.log_div hx.1.ne' hx1.ne']
        congr 1
        ring
      _ = _ := by rw [Real.exp_sub, Real.exp_log hx.1]
  have hxx : 0 < x ∧ x < 1 := hx
  rw [betaPDFReal, if_pos hxx, beta, show u+(1-u) = 1 by ring,
    Real.Gamma_one, div_one, Real.Gamma_mul_Gamma_one_sub, one_div_div,
    show (1-u)-1 = -u by ring, mul_assoc, hp]
  ring

lemma outer_pdf (u : ℝ) (hu : u ∈ Ioo 0 1) : betaPDFReal 2 1 u = 2*u := by
  have h2 : Real.Gamma 2 = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
  have h3 : Real.Gamma 3 = 2 := by simpa using Real.Gamma_nat_eq_factorial 2
  have huu : 0 < u ∧ u < 1 := hu
  rw [betaPDFReal, if_pos huu]
  norm_num [beta, h2, h3, Real.Gamma_one]

lemma exp_moment (c : ℂ) (hc : c ≠ 0) :
    (∫ t in (0 : ℝ)..1, (t : ℂ)*Complex.exp (c*t)) =
      Complex.exp c * (c⁻¹-c⁻¹^2) + c⁻¹^2 := by
  let P : ℝ → ℂ := fun t => Complex.exp (c*t) * ((t : ℂ)*c⁻¹-c⁻¹^2)
  have hd (t : ℝ) : HasDerivAt P ((t : ℂ)*Complex.exp (c*t)) t := by
    have ht : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := (hasDerivAt_id (t : ℂ)).comp_ofReal
    have he := (ht.const_mul c).cexp
    have hp := (ht.mul_const c⁻¹).sub_const (c⁻¹^2)
    convert! he.mul hp using 1 <;> field_simp <;> ring
  have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ)*Complex.exp (c*t)) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => (t : ℂ)*Complex.exp (c*t))).intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t) hint
  simpa [P] using h


lemma real_moment (L : ℝ) :
    (∫ t in (0 : ℝ)..1, t*Real.exp (L*t)*Real.sin (Real.pi*t)) =
      Real.pi * (Real.exp L*((L^2+Real.pi^2)-2*L)-2*L) / (L^2+Real.pi^2)^2 := by
  let c : ℂ := (L : ℂ) + Real.pi*Complex.I
  let D : ℝ := L^2+Real.pi^2
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hc : c ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    have hp : Real.pi = 0 := by simpa [c] using hh
    exact Real.pi_ne_zero hp
  have hcRe : c.re = L := by simp [c]
  have hcIm : c.im = Real.pi := by simp [c]
  have hnorm : Complex.normSq c = D := by
    simp [c, D, Complex.normSq_apply, pow_two]
  have hinvRe : (c⁻¹).re = L/D := by rw [Complex.inv_re, hcRe, hnorm]
  have hinvIm : (c⁻¹).im = -Real.pi/D := by rw [Complex.inv_im, hcIm, hnorm]
  have hinv2Im : (c⁻¹^2).im = -2*L*Real.pi/D^2 := by
    rw [pow_two, Complex.mul_im, hinvRe, hinvIm]
    field_simp
    <;> ring
  have hexp : Complex.exp c = -(Real.exp L : ℂ) := by
    dsimp [c]
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, mul_neg_one]
  have hvalue : (Complex.exp c*(c⁻¹-c⁻¹^2)+c⁻¹^2).im =
      Real.pi*(Real.exp L*(D-2*L)-2*L)/D^2 := by
    simp only [hexp, Complex.add_im, neg_mul, Complex.neg_im, Complex.im_ofReal_mul,
      Complex.sub_im, hinvIm, hinv2Im]
    field_simp
    <;> ring
  have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ)*Complex.exp (c*t)) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => (t : ℂ)*Complex.exp (c*t))).intervalIntegrable 0 1
  have heq : (∫ t in (0 : ℝ)..1, t*Real.exp (L*t)*Real.sin (Real.pi*t)) =
      (∫ t in (0 : ℝ)..1, (t : ℂ)*Complex.exp (c*t)).im := by
    calc
      _ = ∫ t in (0 : ℝ)..1, ((t : ℂ)*Complex.exp (c*t)).im := by
        apply intervalIntegral.integral_congr
        intro t ht
        simp [c, Complex.mul_im, Complex.mul_re, Complex.exp_im, mul_assoc]
      _ = _ := by convert! intervalIntegral.intervalIntegral_im hint using 1
  rw [heq, exp_moment c hc]
  exact hvalue

theorem whole : type_of% @OMA.S_mo_55147.main := by
  intro x hx
  dsimp only
  let L : ℝ := Real.log (x/(1-x))
  let D : ℝ := L^2+Real.pi^2
  change (∫ u in (0 : ℝ)..1, betaPDFReal u (1-u) x * betaPDFReal 2 1 u) =
    2/(x*D^2)*(Real.exp L*(D-2*L)-2*L)
  have hi : (∫ u in (0 : ℝ)..1, betaPDFReal u (1-u) x * betaPDFReal 2 1 u) =
      (2/(Real.pi*x)) * (∫ u in (0 : ℝ)..1, u*Real.exp (L*u)*Real.sin (Real.pi*u)) := by
    calc
      _ = ∫ u in (0 : ℝ)..1, (2/(Real.pi*x)) *
          (u*Real.exp (L*u)*Real.sin (Real.pi*u)) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)
        intro u hu
        change betaPDFReal u (1-u) x * betaPDFReal 2 1 u =
          (2/(Real.pi*x)) * (u*Real.exp (L*u)*Real.sin (Real.pi*u))
        rw [child_pdf x u hx, outer_pdf u hu]
        dsimp [L]
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hm : (∫ u in (0 : ℝ)..1, u*Real.exp (L*u)*Real.sin (Real.pi*u)) =
      Real.pi*(Real.exp L*(D-2*L)-2*L)/D^2 := real_moment L
  rw [hi, hm]
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hx0 : x ≠ 0 := hx.1.ne'
  field_simp [Real.pi_ne_zero]
  <;> ring

end D7Beta

theorem OMA.solution : type_of% @OMA.S_mo_55147.main := D7Beta.whole
