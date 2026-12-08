import OMAStatements.S_mo_473972

open MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_473972

abbrev E := Ambient 2
noncomputable def c (i : Fin 2) : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
noncomputable def xy (a b : ℝ) : E := WithLp.toLp 2 ![a,b]
noncomputable def mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1/2]
noncomputable def pol (x : E) : ℝ := 3 * c 0 x - c 0 x * (c 1 x)^2 + (1/6) * (c 0 x)^3
noncomputable def p (x : E) : ℝ := 3 - (c 1 x)^2 + (1/2) * (c 0 x)^2
noncomputable def q (x : E) : ℝ := -2 * c 0 x * c 1 x
noncomputable def r (x : E) : ℝ := -c 0 x * c 1 x
noncomputable def gp (x : E) : E := xy (p x) (q x)

@[simp] lemma c_apply (i : Fin 2) (x : E) : c i x = x i := rfl
@[simp] lemma xy_zero (a b : ℝ) : xy a b 0 = a := by simp [xy]
@[simp] lemma xy_one (a b : ℝ) : xy a b 1 = b := by simp [xy]

lemma inprod (x y : E) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma m_apply (x : E) : Matrix.toEuclideanLin mat x = xy (x 0) (x 1 / 2) := by
  change Matrix.toLpLin 2 2 mat x = _
  ext i
  fin_cases i <;> simp [mat, Matrix.toLpLin_apply]
  ring

lemma nsq (x : E) : ‖x‖ ^ 2 = (x 0)^2 + (x 1)^2 := by
  rw [← real_inner_self_eq_norm_sq, inprod]
  ring

lemma bounds (x : E) : (1/2 : ℝ) * ‖x‖ ^ 2 ≤ inner ℝ (Matrix.toEuclideanLin mat x) x ∧
    inner ℝ (Matrix.toEuclideanLin mat x) x ≤ (1 : ℝ) * ‖x‖ ^ 2 := by
  simp only [nsq, m_apply, inprod, xy_zero, xy_one]
  constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

lemma pol_smooth : ContDiff ℝ ∞ pol := by unfold pol; fun_prop
lemma p_smooth : ContDiff ℝ ∞ p := by unfold p; fun_prop
lemma q_smooth : ContDiff ℝ ∞ q := by unfold q; fun_prop
lemma r_smooth : ContDiff ℝ ∞ r := by unfold r; fun_prop
lemma gp_cont : Continuous gp := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · simpa using p_smooth.continuous
  · simpa using q_smooth.continuous

lemma pol_deriv (x v : E) : (fderiv ℝ pol x) v = p x * v 0 + q x * v 1 := by
  have hx := (c 0).hasFDerivAt (x := x)
  have hy := (c 1).hasFDerivAt (x := x)
  have h := ((hx.const_mul 3).sub (hx.mul (hy.pow 2))).add ((hx.pow 3).const_mul (1/6))
  change HasFDerivAt pol _ x at h
  rw [h.fderiv]
  simp [p, q]
  ring

lemma p_deriv (x : E) : (fderiv ℝ p x) (xy 1 0) = x 0 := by
  have hx := (c 0).hasFDerivAt (x := x)
  have hy := (c 1).hasFDerivAt (x := x)
  have h := ((hasFDerivAt_const (c := (3 : ℝ)) (x := x)).sub (hy.pow 2)).add
    ((hx.pow 2).const_mul (1/2))
  change HasFDerivAt p _ x at h
  rw [h.fderiv]
  simp

lemma r_deriv (x : E) : (fderiv ℝ r x) (xy 0 1) = -x 0 := by
  have h := ((c 0).hasFDerivAt (x := x)).neg.mul ((c 1).hasFDerivAt (x := x))
  change HasFDerivAt r _ x at h
  rw [h.fderiv]
  simp

lemma grad_eq (x : E) : gradient pol x = gp x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  ext v
  rw [toDual_gradient, pol_deriv]
  change _ = inner ℝ (gp x) v
  simp [inprod, gp]

lemma test_int (f : E → ℝ) (hf : Continuous f) (φ : SmoothTest 2) (v : E) :
    Integrable (fun x => f x * (fderiv ℝ φ x) v) := by
  have hφ' : Continuous (fun x => (fderiv ℝ φ x) v) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hf.mul hφ').integrable_of_hasCompactSupport (φ.hasCompactSupport.fderiv_apply ℝ v).mul_left

lemma ibp (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (φ : SmoothTest 2) (v : E) :
    (∫ x, f x * (fderiv ℝ φ x) v) = -(∫ x, (fderiv ℝ f x) v * φ x) := by
  have hf' : Continuous (fun x => (fderiv ℝ f x) v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hf'.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left)
    (test_int f hf.continuous φ v)
    ((hf.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => φ.contDiff.differentiable (by simp) x)

lemma compact_lp {F : Type*} [NormedAddCommGroup F] {f : E → F} (hf : Continuous f)
    {K : Set E} (hK : IsCompact K) : MemLp f 2 (volume.restrict K) := by
  have : IsFiniteMeasure ((volume : Measure E).restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact hC x hx

lemma weakgrad : IsLocL2WeakGradient pol gp := by
  constructor
  · exact fun K hK => ⟨compact_lp pol_smooth.continuous hK, compact_lp gp_cont hK⟩
  · intro φ v
    simp only [inner_gradient_left, ← grad_eq]
    simpa only [mul_comm (φ _) _] using ibp pol pol_smooth φ v

lemma weakpde (φ : SmoothTest 2) : (∫ x, inner ℝ (Matrix.toEuclideanLin mat (gp x)) (gradient φ x)) = 0 := by
  have h (x : E) : inner ℝ (Matrix.toEuclideanLin mat (gp x)) (gradient φ x) =
      p x * (fderiv ℝ φ x) (xy 1 0) + r x * (fderiv ℝ φ x) (xy 0 1) := by
    simp only [← inner_gradient_left, m_apply, gp, inprod, xy_zero, xy_one, q, r]
    ring
  simp_rw [h]
  rw [integral_add (test_int p p_smooth.continuous φ _) (test_int r r_smooth.continuous φ _),
    ibp p p_smooth, ibp r r_smooth]
  simp_rw [p_deriv, r_deriv, neg_mul, integral_neg]
  ring

abbrev S := Metric.sphere (0 : E) 1
noncomputable def density (x : E) : ℝ := (c 0 x)^2 * (c 1 x)^2 * (3 - 2 * (c 1 x)^2 + (c 0 x)^2 / 2)

lemma density_formula (x : E) :
    inner ℝ (Matrix.toEuclideanLin mat (gradient pol x)) x *
        inner ℝ ((1 : ℝ) • gradient pol x - Matrix.toEuclideanLin mat (gradient pol x)) x = -density x := by
  simp only [grad_eq, m_apply, one_smul, gp, inprod, PiLp.sub_apply, xy_zero, xy_one, p, q, density, c_apply]
  ring

lemma density_pos : 0 < ∫ x : S, density x.val ∂(volume : Measure E).toSphere := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hc : Continuous (fun x : S => density x.val) := by unfold density; fun_prop
  have hn (x : S) : 0 ≤ density x.val := by
    have hnorm := x.property
    rw [Metric.mem_sphere, dist_zero_right] at hnorm
    have hsq := nsq x.val
    rw [hnorm, one_pow] at hsq
    have hcoeff : 0 ≤ 3 - 2 * (x.val 1)^2 + (x.val 0)^2 / 2 := by
      nlinarith [sq_nonneg (x.val 0)]
    simpa only [density, c_apply] using mul_nonneg (mul_nonneg (sq_nonneg (x.val 0)) (sq_nonneg (x.val 1))) hcoeff
  let z : E := xy (3/5) (4/5)
  have hz : ‖z‖ ^ 2 = 1 := by norm_num [nsq, z]
  have hz' : z ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg z]
  have hz'' : density (⟨z, hz'⟩ : S).val ≠ 0 := by norm_num [density, z]
  exact integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hn hz''

end OMA.S_mo_473972

open OMA.S_mo_473972

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473972.main) := by
  intro h
  have H := h 2 (by norm_num) mat (Matrix.isSymm_diagonal _) (1/2) 1 (by norm_num)
    (by norm_num) bounds pol gp weakgrad weakpde pol pol_smooth Filter.EventuallyEq.rfl
  simp_rw [density_formula, integral_neg] at H
  linarith [density_pos]
