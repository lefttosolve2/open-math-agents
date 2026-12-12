import OMAStatements.S_mo_477352
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_477352 MeasureTheory Set Complex

private lemma rootSq (z : ℂ) (r : ℝ) : root z r ^ 2 = z - r :=
  Complex.cpow_ofNat_inv_pow _ 2

private lemma rootPos {z : ℂ} (hz : 0 < z.im) (r : ℝ) : 0 < (root z r).re := by
  rcases lt_trichotomy (root z r).re 0 with h|h|h
  · have hn := Complex.sq_cpow_two_inv (x := -root z r) (by simpa using h)
    rw [neg_sq, rootSq] at hn
    have he : root z r = -root z r := hn
    have he' := congrArg Complex.re he
    rw [Complex.neg_re] at he'
    linarith
  · have hsq := congrArg Complex.im (rootSq z r)
    simp [pow_two, h] at hsq
    linarith
  · exact h

private lemma neOfReal {a : ℂ} (h : 0 < a.re) : a ≠ 0 := by
  intro e
  simp [e] at h

private noncomputable def green (z : ℂ) (r t : ℝ) : ℂ :=
  -1 / (2 * root z r) * Complex.exp (-root z r * |t| : ℂ)

private lemma greenContinuous {z : ℂ} (hz : 0 < z.im) :
    Continuous (Function.uncurry (green z)) := by
  have hc : Continuous (fun x : ℝ × ℝ => root z x.1) := by
    apply Continuous.cpow (continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst))
      continuous_const
    intro x
    exact Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hz.ne']))
  apply Continuous.mul
  · exact continuous_const.div (continuous_const.mul hc) fun x =>
      mul_ne_zero two_ne_zero (neOfReal (rootPos hz x.1))
  · exact Complex.continuous_exp.comp
      (hc.neg.mul (Complex.continuous_ofReal.comp continuous_snd.abs))

private lemma greenBound {z : ℂ} (hz : 0 < z.im) (r t : ℝ) :
    ‖green z r t‖ ≤ 1 / (2 * Real.sqrt z.im) := by
  have ha := rootPos hz r
  have hs : Real.sqrt z.im ≤ ‖root z r‖ := by
    rw [Real.sqrt_le_left (norm_nonneg _), ← norm_pow, rootSq]
    simpa [abs_of_pos hz] using Complex.abs_im_le_norm (z - r)
  have he : ‖Complex.exp (-root z r * |t| : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _)
  unfold green
  rw [norm_mul, norm_div, norm_neg, norm_one, norm_mul, norm_ofNat]
  refine (mul_le_of_le_one_right (by positivity) he).trans ?_
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)

private lemma transform {a : ℂ} (ha : 0 < a.re) (ξ : ℝ) :
    let f := fun t : ℝ => Complex.exp (-a * |t| : ℂ) * wave ξ t
    Integrable f ∧ (∫ t : ℝ, f t) = 1 / (a - I * ξ) + 1 / (a + I * ξ) := by
  intro f
  have hm : 0 < (a - I * ξ).re := by simpa
  have hp : (-(a + I * ξ)).re < 0 := by simpa
  have hl : EqOn f (fun t => Complex.exp ((a - I * ξ) * t)) (Iic 0) := by
    intro t ht
    dsimp [f, wave]
    rw [abs_of_nonpos (mem_Iic.mp ht), Complex.ofReal_neg, ← Complex.exp_add]
    congr 1
    ring
  have hr : EqOn f (fun t => Complex.exp ((-(a + I * ξ)) * t)) (Ioi 0) := by
    intro t ht
    dsimp [f, wave]
    rw [abs_of_pos (mem_Ioi.mp ht), ← Complex.exp_add]
    congr 1
    ring
  have hL : IntegrableOn f (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hm 0).congr_fun hl.symm measurableSet_Iic
  have hR : IntegrableOn f (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hp 0).congr_fun hr.symm measurableSet_Ioi
  constructor
  · simpa using hL.union hR
  · rw [← intervalIntegral.integral_Iic_add_Ioi hL hR,
      setIntegral_congr_fun measurableSet_Iic hl, setIntegral_congr_fun measurableSet_Ioi hr,
      integral_exp_mul_complex_Iic hm 0, integral_exp_mul_complex_Ioi hp 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]

private lemma greenTransform {z : ℂ} (hz : 0 < z.im) (r ξ : ℝ) :
    Integrable (fun t => green z r t * wave ξ t) ∧
    (∫ t : ℝ, green z r t * wave ξ t) = ((r : ℂ) - z - (ξ : ℂ) ^ 2)⁻¹ := by
  have hp := rootPos hz r
  have ha := neOfReal hp
  have hb : root z r - I * ξ ≠ 0 := neOfReal (by simpa using hp)
  have hc : root z r + I * ξ ≠ 0 := neOfReal (by simpa using hp)
  have hfac : (r : ℂ) - z - (ξ : ℂ) ^ 2 =
      -((root z r - I * ξ) * (root z r + I * ξ)) := by
    calc
      _ = -(root z r ^ 2 - (I * ξ) ^ 2) := by
        rw [rootSq, mul_pow, Complex.I_sq]
        ring
      _ = _ := by ring
  simp only [green, mul_assoc]
  constructor
  · exact (transform hp ξ).1.const_mul _
  · rw [integral_const_mul, (transform hp ξ).2, hfac]
    field_simp
    ring

private lemma sliceSquare {z : ℂ} (hz : 0 < z.im) (r : ℝ) :
    ((r : ℂ) - z)⁻¹ = -4 * green z r 0 ^ 2 := by
  have ha := neOfReal (rootPos hz r)
  have e : (r : ℂ) - z = -root z r ^ 2 := by rw [rootSq]; ring
  simp only [green, abs_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, e]
  field_simp
  ring

private lemma fullSquare {z : ℂ} (hz : 0 < z.im) (r : ℝ) :
    (∫ t : ℝ, green z r t * green z r (-t)) = 1 / (4 * root z r ^ 3) ∧
      (∫ t : ℝ, green z r t * green z r (-t)) ≠ (green z r 0) ^ 2 := by
  have ha := neOfReal (rootPos hz r)
  have hb : 0 < (2 * root z r).re := by
    simpa [two_mul] using add_pos (rootPos hz r) (rootPos hz r)
  have h : (∫ t : ℝ, green z r t * green z r (-t)) = 1 / (4 * root z r ^ 3) := by
    have e : ∀ t : ℝ, green z r t * green z r (-t) =
        (-1 / (2 * root z r)) ^ 2 *
          (Complex.exp (-(2 * root z r) * |t| : ℂ) * wave 0 t) := by
      intro t
      simp only [green, abs_neg, wave, Complex.ofReal_zero, mul_zero, zero_mul,
        Complex.exp_zero, mul_one]
      rw [mul_mul_mul_comm, ← Complex.exp_add, ← sq]
      have harg : -root z r * (↑|t| : ℂ) + -root z r * ↑|t| = -(2 * root z r) * ↑|t| := by
        ring
      rw [harg]
    simp_rw [e]
    rw [integral_const_mul, (transform hb 0).2]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, add_zero]
    field_simp
    ring
  refine ⟨h, ?_⟩
  rw [h]
  simp only [green, abs_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  intro he
  field_simp at he
  have he' : root z r = 1 := by
    apply mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num)
    rw [← he]
    ring
  have hsq := congrArg Complex.im (rootSq z r)
  simp [he'] at hsq
  linarith

-- In particular the bound is uniform even where the real part of the root
-- tends to zero. This justifies the exchange of integrals in continuous spectrum.
private lemma normIntegralBound {z : ℂ} (hz : 0 < z.im) (r ξ : ℝ) :
    (∫ t : ℝ, ‖green z r t * wave ξ t‖) ≤ 2 / z.im := by
  have hp := rootPos hz r
  have hn := norm_pos_iff.mpr (neOfReal hp)
  have hw : ∀ t : ℝ, ‖wave ξ t‖ = 1 := by
    intro t
    simp [wave, Complex.norm_exp]
  have hi : z.im ≤ 2 * (‖root z r‖ * (root z r).re) := by
    have hs := congrArg Complex.im (rootSq z r)
    simp [pow_two] at hs
    nlinarith [mul_le_mul_of_nonneg_right (Complex.im_le_norm (root z r)) hp.le]
  simp_rw [norm_mul, hw, mul_one]
  simp only [green, norm_mul, norm_div, norm_neg, norm_one, norm_ofNat, Complex.norm_exp,
    Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [integral_const_mul, integral_comp_abs (f := fun t => Real.exp (-(root z r).re * t)),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hp) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]
  calc
    _ = 1 / (‖root z r‖ * (root z r).re) := by field_simp
    _ ≤ _ := (div_le_div_iff₀ (mul_pos hn hp) hz).mpr (by simpa using hi)

private lemma weakFormula {z : ℂ} (hz : 0 < z.im) : WeakRelation z (green z) := by
  intro μ _
  have hc := greenContinuous hz
  constructor
  · refine continuous_of_dominated (F := fun t r => green z r t)
      (bound := fun _ => 1 / (2 * Real.sqrt z.im)) ?_ ?_ (integrable_const _) ?_
    · intro t
      have h : Continuous ((Function.uncurry (green z)) ∘ (fun r : ℝ => (r,t))) :=
        hc.comp (continuous_id.prodMk continuous_const)
      exact h.aestronglyMeasurable
    · exact fun t => Filter.Eventually.of_forall fun r => greenBound hz r t
    · refine Filter.Eventually.of_forall fun r => ?_
      change Continuous ((Function.uncurry (green z)) ∘ (fun t : ℝ => (r,t)))
      exact hc.comp (continuous_const.prodMk continuous_id)
  · intro ξ
    let F := fun r t : ℝ => green z r t * wave ξ t
    have hF : Continuous (Function.uncurry F) := by
      have hw : Continuous (fun p : ℝ × ℝ => wave ξ p.2) := by
        unfold wave
        fun_prop
      exact hc.mul hw
    have hi : Integrable (Function.uncurry F) (μ.prod volume) := by
      refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · exact Filter.Eventually.of_forall fun r => (greenTransform hz r ξ).1
      · refine (integrable_const (2 / z.im)).mono'
          hF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
        refine Filter.Eventually.of_forall fun r => ?_
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact normIntegralBound hz r ξ
    have he : ∀ t, (∫ r, green z r t ∂μ) * wave ξ t = ∫ r, F r t ∂μ := by
      intro t
      exact (integral_mul_const _ _).symm
    simp_rw [he]
    refine ⟨hi.integral_prod_right, ?_⟩
    rw [← integral_integral_swap hi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun r => (greenTransform hz r ξ).2)

theorem OMA.solution : type_of% @OMA.S_mo_477352.main := by
  intro z hz
  refine ⟨green z, greenContinuous hz, fun _ _ => rfl, greenBound hz,
    greenTransform hz, weakFormula hz, ?_, ?_, fullSquare hz⟩
  · intro r
    simpa [wave] using (greenTransform hz r 0).2
  · intro X s v
    funext x
    simp only [act, Pi.smul_apply, smul_eq_mul, sliceSquare hz]
    ring
