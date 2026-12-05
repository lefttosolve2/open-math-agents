import OMAStatements.S_mo_350314
import Mathlib

open MeasureTheory

theorem OMA.mo350314_moment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX0 : ∀ ω, 0 ≤ X ω) (h1 : Integrable X μ)
    (h2 : Integrable (fun ω => X ω ^ 2) μ) (h3 : Integrable (fun ω => X ω ^ 3) μ) :
    (∫ ω, X ω ∂μ) * (∫ ω, X ω ^ 2 ∂μ) ≤ ∫ ω, X ω ^ 3 ∂μ := by
  have key : ∀ a : ℝ, 0 ≤ a →
      a * (∫ ω, X ω ^ 2 ∂μ) + a ^ 2 * (∫ ω, X ω ∂μ) - a ^ 3 ≤ ∫ ω, X ω ^ 3 ∂μ := by
    intro a ha0
    have hpt : ∀ ω, a * X ω ^ 2 + a ^ 2 * X ω - a ^ 3 ≤ X ω ^ 3 := by
      intro ω
      nlinarith [mul_nonneg (sq_nonneg (X ω - a)) (add_nonneg (hX0 ω) ha0)]
    have hint : Integrable (fun ω => a * X ω ^ 2 + a ^ 2 * X ω - a ^ 3) μ :=
      ((h2.const_mul a).add (h1.const_mul (a ^ 2))).sub (integrable_const _)
    have := integral_mono hint h3 hpt
    rw [integral_sub (f := fun ω => a * X ω ^ 2 + a ^ 2 * X ω) (g := fun _ => a ^ 3)
        ((h2.const_mul a).add (h1.const_mul (a ^ 2))) (integrable_const _),
      integral_add (f := fun ω => a * X ω ^ 2) (g := fun ω => a ^ 2 * X ω)
        (h2.const_mul a) (h1.const_mul (a ^ 2)), integral_const_mul,
      integral_const_mul, integral_const] at this
    simpa using this
  have h := key (∫ ω, X ω ∂μ) (integral_nonneg hX0)
  nlinarith [h]

theorem OMA.solution : type_of% @OMA.S_mo_350314.main := by
  intro n Ω _ μ _ Z f M hZ hmean hf hM i
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)) (hM 0)
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hfd' : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable (by norm_num)
  have hfc : Continuous f := hf.continuous
  have hfc' : Continuous (fderiv ℝ f) := hf1.continuous
  -- Lipschitz bound for the derivative
  have hD : ∀ z, ‖fderiv ℝ f z - fderiv ℝ f 0‖ ≤ M * ‖z‖ := by
    intro z
    have := (convex_univ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ f)
      (x := 0) (y := z) (C := M)
      (fun x _ => hfd' x) (fun x _ => hM x) (Set.mem_univ _) (Set.mem_univ _)
    simpa using this
  -- first order Taylor bound
  have hg : ∀ z, |f z - f 0 - fderiv ℝ f 0 z| ≤ M * ‖z‖ ^ 2 := by
    intro z
    have := (convex_closedBall (0 : OMA.S_mo_350314.Vector n) ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
      (𝕜 := ℝ) (f := f) (φ := fderiv ℝ f 0) (C := M * ‖z‖) (x := 0) (y := z)
      (fun x _ => hfd x)
      (fun x hx => (hD x).trans (mul_le_mul_of_nonneg_left (by simpa using hx) hM0))
      (by simp) (by simp)
    simpa [Real.norm_eq_abs, pow_two, mul_assoc] using this
  -- integrability
  have hZm : AEStronglyMeasurable Z μ := hZ.aestronglyMeasurable
  have hX3 : Integrable (fun ω => ‖Z ω‖ ^ 3) μ := by
    have : MemLp Z ((3 : ℕ) : ENNReal) μ := by simpa using hZ
    exact this.integrable_norm_pow (by norm_num)
  have hX2 : Integrable (fun ω => ‖Z ω‖ ^ 2) μ := by
    have : MemLp Z ((2 : ℕ) : ENNReal) μ := hZ.mono_exponent (by norm_num)
    exact this.integrable_norm_pow (by norm_num)
  have hX1 : Integrable (fun ω => ‖Z ω‖) μ := (hZ.integrable (by norm_num)).norm
  have hcoord : ∀ ω, |Z ω i| ≤ ‖Z ω‖ := fun ω => by
    simpa using PiLp.norm_apply_le (Z ω) i
  have hZim : AEStronglyMeasurable (fun ω => Z ω i) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hZm
  have hZi : Integrable (fun ω => Z ω i) μ :=
    hX1.mono' hZim (Filter.Eventually.of_forall fun ω => by simpa using hcoord ω)
  have hZiZm : AEStronglyMeasurable (fun ω => (Z ω i) • Z ω) μ := hZim.smul hZm
  have hZiZb : ∀ ω, ‖(Z ω i) • Z ω‖ ≤ ‖Z ω‖ ^ 2 := by
    intro ω
    rw [norm_smul, Real.norm_eq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right (hcoord ω) (norm_nonneg _)
  have hZiZ : Integrable (fun ω => (Z ω i) • Z ω) μ :=
    hX2.mono' hZiZm (Filter.Eventually.of_forall hZiZb)
  have hcn : ‖∫ s, (Z s i) • Z s ∂μ‖ ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ :=
    norm_integral_le_of_norm_le hX2 (Filter.Eventually.of_forall hZiZb)
  have h1 : ∫ ω, Z ω i ∂μ = 0 := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (μ := μ) (φ := Z)
      (hZ.integrable (by norm_num))
    rw [hmean] at this
    simpa using this
  set c : OMA.S_mo_350314.Vector n := ∫ s, (Z s i) • Z s ∂μ with hc
  set L := fderiv ℝ f 0 with hL
  have h2 : ∫ ω, L ((Z ω i) • Z ω) ∂μ = L c := L.integral_comp_comm hZiZ
  have hGm : AEStronglyMeasurable (fun ω => Z ω i * (f (Z ω) - f 0 - L (Z ω))) μ :=
    hZim.mul (((hfc.comp_aestronglyMeasurable hZm).sub aestronglyMeasurable_const).sub
      (L.continuous.comp_aestronglyMeasurable hZm))
  have hGb : ∀ ω, ‖Z ω i * (f (Z ω) - f 0 - L (Z ω))‖ ≤ M * ‖Z ω‖ ^ 3 := by
    intro ω
    rw [Real.norm_eq_abs, abs_mul]
    calc |Z ω i| * |f (Z ω) - f 0 - L (Z ω)| ≤ ‖Z ω‖ * (M * ‖Z ω‖ ^ 2) :=
          mul_le_mul (hcoord ω) (hg _) (abs_nonneg _) (norm_nonneg _)
      _ = M * ‖Z ω‖ ^ 3 := by ring
  have hG : Integrable (fun ω => Z ω i * (f (Z ω) - f 0 - L (Z ω))) μ :=
    (hX3.const_mul M).mono' hGm (Filter.Eventually.of_forall hGb)
  have hDm : AEStronglyMeasurable (fun ω => (fderiv ℝ f (Z ω) - L) c) μ :=
    (ContinuousLinearMap.apply ℝ ℝ c).continuous.comp_aestronglyMeasurable
      ((hfc'.comp_aestronglyMeasurable hZm).sub aestronglyMeasurable_const)
  have hDb : ∀ ω, ‖(fderiv ℝ f (Z ω) - L) c‖ ≤ (M * ‖c‖) * ‖Z ω‖ := by
    intro ω
    calc ‖(fderiv ℝ f (Z ω) - L) c‖ ≤ ‖fderiv ℝ f (Z ω) - L‖ * ‖c‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * ‖Z ω‖) * ‖c‖ := mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)
      _ = (M * ‖c‖) * ‖Z ω‖ := by ring
  have hDi : Integrable (fun ω => (fderiv ℝ f (Z ω) - L) c) μ :=
    (hX1.const_mul (M * ‖c‖)).mono' hDm (Filter.Eventually.of_forall hDb)
  have hA : ∫ ω, Z ω i * f (Z ω) ∂μ
      = L c + ∫ ω, Z ω i * (f (Z ω) - f 0 - L (Z ω)) ∂μ := by
    have hpt : (fun ω => Z ω i * f (Z ω)) = fun ω => f 0 * Z ω i + L ((Z ω i) • Z ω)
        + Z ω i * (f (Z ω) - f 0 - L (Z ω)) := by
      funext ω
      rw [map_smul, smul_eq_mul]; ring
    rw [hpt, integral_add (f := fun ω => f 0 * Z ω i + L ((Z ω i) • Z ω))
        (g := fun ω => Z ω i * (f (Z ω) - f 0 - L (Z ω)))
        ((hZi.const_mul _).add (L.integrable_comp hZiZ)) hG,
      integral_add (f := fun ω => f 0 * Z ω i) (g := fun ω => L ((Z ω i) • Z ω))
        (hZi.const_mul _) (L.integrable_comp hZiZ), integral_const_mul, h1, h2]
    ring
  have hB : ∫ ω, fderiv ℝ f (Z ω) c ∂μ = L c + ∫ ω, (fderiv ℝ f (Z ω) - L) c ∂μ := by
    have hpt : (fun ω => fderiv ℝ f (Z ω) c) = fun ω => L c + (fderiv ℝ f (Z ω) - L) c := by
      funext ω
      simp
    rw [hpt, integral_add (f := fun _ => L c) (g := fun ω => (fderiv ℝ f (Z ω) - L) c)
        (integrable_const _) hDi, integral_const]
    simp
  have e1 : |∫ ω, Z ω i * (f (Z ω) - f 0 - L (Z ω)) ∂μ| ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    have := norm_integral_le_of_norm_le (hX3.const_mul M) (Filter.Eventually.of_forall hGb)
    rwa [Real.norm_eq_abs, integral_const_mul] at this
  have e2 : |∫ ω, (fderiv ℝ f (Z ω) - L) c ∂μ| ≤ M * ‖c‖ * ∫ ω, ‖Z ω‖ ∂μ := by
    have := norm_integral_le_of_norm_le (hX1.const_mul (M * ‖c‖))
      (Filter.Eventually.of_forall hDb)
    rwa [Real.norm_eq_abs, integral_const_mul] at this
  have hmom : (∫ ω, ‖Z ω‖ ∂μ) * (∫ ω, ‖Z ω‖ ^ 2 ∂μ) ≤ ∫ ω, ‖Z ω‖ ^ 3 ∂μ :=
    OMA.mo350314_moment μ (fun ω => ‖Z ω‖) (fun ω => norm_nonneg _) hX1 hX2 hX3
  have ha0 : 0 ≤ ∫ ω, ‖Z ω‖ ∂μ := integral_nonneg fun ω => norm_nonneg _
  have e3 : M * ‖c‖ * ∫ ω, ‖Z ω‖ ∂μ ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    calc M * ‖c‖ * ∫ ω, ‖Z ω‖ ∂μ ≤ M * (∫ ω, ‖Z ω‖ ^ 2 ∂μ) * ∫ ω, ‖Z ω‖ ∂μ := by gcongr
      _ = M * ((∫ ω, ‖Z ω‖ ∂μ) * (∫ ω, ‖Z ω‖ ^ 2 ∂μ)) := by ring
      _ ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by gcongr
  rw [hA, hB]
  have e1' := abs_le.mp e1
  have e2' := abs_le.mp e2
  rw [abs_le]
  constructor <;> linarith [e1'.1, e1'.2, e2'.1, e2'.2]
