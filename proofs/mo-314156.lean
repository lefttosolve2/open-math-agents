import OMAStatements.S_mo_314156

-- Problem: Trace of the integral operator with kernel min(x,y)
-- Upstream: statements/mo-314156.lean (declaration OMA.S_mo_314156.main)
-- Credit: @scott-cmd11 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_314156.Proof

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

/-- Upper level set `{x : ℝ≥0 | t ≤ (x : ℝ)}`. -/
private def upperSet (t : ℝ) : Set ℝ≥0 := {x : ℝ≥0 | t ≤ (x : ℝ)}

private lemma measurableSet_upperSet (t : ℝ) : MeasurableSet (upperSet t) :=
  isClosed_le continuous_const NNReal.continuous_coe |>.measurableSet

private lemma measurableSet_upperRel :
    MeasurableSet {p : ℝ × ℝ≥0 | p.1 ≤ (p.2 : ℝ)} :=
  isClosed_le continuous_fst (NNReal.continuous_coe.comp continuous_snd) |>.measurableSet

/-- Indicator of `upperSet t` as an element of `Lp ℝ 2 π`. -/
private noncomputable def indL2 (π : Measure ℝ≥0) [IsProbabilityMeasure π] (t : ℝ) : Lp ℝ 2 π :=
  (memLp_indicator_const (2 : ℝ≥0∞) (measurableSet_upperSet t) (1 : ℝ)
    (Or.inr (measure_ne_top π _))).toLp _

private lemma inner_indL2 (π : Measure ℝ≥0) [IsProbabilityMeasure π] (t : ℝ) (f : Lp ℝ 2 π) :
    ⟪indL2 π t, f⟫ = ∫ x, (upperSet t).indicator (1 : ℝ≥0 → ℝ) x * f x ∂π := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  have h1 := (memLp_indicator_const (2 : ℝ≥0∞) (measurableSet_upperSet t) (1 : ℝ)
    (Or.inr (measure_ne_top π _))).coeFn_toLp
  filter_upwards [h1] with x hx
  change f x * (indL2 π t) x = (upperSet t).indicator (1 : ℝ≥0 → ℝ) x * f x
  rw [indL2, hx, mul_comm]
  rfl

private lemma norm_sq_indL2 (π : Measure ℝ≥0) [IsProbabilityMeasure π] (t : ℝ) :
    ‖indL2 π t‖ ^ 2 = (π (upperSet t)).toReal := by
  rw [← real_inner_self_eq_norm_sq, inner_indL2]
  have h1 := (memLp_indicator_const (2 : ℝ≥0∞) (measurableSet_upperSet t) (1 : ℝ)
    (Or.inr (measure_ne_top π _))).coeFn_toLp
  have heq : (fun x => (upperSet t).indicator (1 : ℝ≥0 → ℝ) x * (indL2 π t) x) =ᵐ[π]
      (upperSet t).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [h1] with x hx
    simp only [indL2, hx]
    by_cases h : x ∈ upperSet t <;> simp [h]
  rw [integral_congr_ae heq, integral_indicator_const _ (measurableSet_upperSet t)]
  simp [Measure.real]

/-- `∫ t in Ioi 0, 1_{t ≤ x} * 1_{t ≤ y} = min x y`. -/
private lemma integral_indicator_min (x y : ℝ≥0) :
    ∫ t in Ioi (0 : ℝ),
      (upperSet t).indicator (1 : ℝ≥0 → ℝ) x * (upperSet t).indicator (1 : ℝ≥0 → ℝ) y =
    min (x : ℝ) (y : ℝ) := by
  have heq : ∀ t : ℝ,
      (upperSet t).indicator (1 : ℝ≥0 → ℝ) x * (upperSet t).indicator (1 : ℝ≥0 → ℝ) y =
      (Iic (min (x : ℝ) (y : ℝ))).indicator (fun _ => (1 : ℝ)) t := by
    intro t
    by_cases h : t ≤ min (x : ℝ) (y : ℝ)
    · have hx : t ≤ (x : ℝ) := le_trans h (min_le_left _ _)
      have hy : t ≤ (y : ℝ) := le_trans h (min_le_right _ _)
      simp [upperSet, h, hx, hy]
    · have hnot : ¬ (t ≤ (x : ℝ) ∧ t ≤ (y : ℝ)) := fun ⟨hx, hy⟩ => h (le_min hx hy)
      by_cases hx : t ≤ (x : ℝ)
      · have hy : ¬ t ≤ (y : ℝ) := fun hy => hnot ⟨hx, hy⟩
        simp [upperSet, h, hx, hy]
      · simp [upperSet, h, hx]
  simp_rw [heq]
  rw [integral_indicator_const _ measurableSet_Iic]
  simp only [Measure.real, smul_eq_mul, mul_one]
  rw [Measure.restrict_apply measurableSet_Iic]
  have hinter : Iic (min (x : ℝ) (y : ℝ)) ∩ Ioi (0 : ℝ) = Ioc 0 (min (x : ℝ) (y : ℝ)) := by
    ext t; simp [and_comm]
  rw [hinter, Real.volume_Ioc, sub_zero]
  have hnn : (0 : ℝ) ≤ min (x : ℝ) (y : ℝ) := le_min x.coe_nonneg y.coe_nonneg
  exact ENNReal.toReal_ofReal hnn

/-- `∫⁻ t in Ioi 0, 1_{t ≤ x} * 1_{t ≤ y} = ENNReal.ofReal (min x y)`. -/
private lemma lintegral_indicator_min (x y : ℝ≥0) :
    ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal |(upperSet t).indicator (1 : ℝ≥0 → ℝ) x *
        (upperSet t).indicator (1 : ℝ≥0 → ℝ) y| =
    ENNReal.ofReal (min (x : ℝ) (y : ℝ)) := by
  have heq : ∀ t : ℝ,
      ENNReal.ofReal |(upperSet t).indicator (1 : ℝ≥0 → ℝ) x *
        (upperSet t).indicator (1 : ℝ≥0 → ℝ) y| =
      (Iic (min (x : ℝ) (y : ℝ))).indicator (fun _ => (1 : ℝ≥0∞)) t := by
    intro t
    by_cases h : t ≤ min (x : ℝ) (y : ℝ)
    · have hx : t ≤ (x : ℝ) := le_trans h (min_le_left _ _)
      have hy : t ≤ (y : ℝ) := le_trans h (min_le_right _ _)
      simp [upperSet, h, hx, hy]
    · have hnot : ¬ (t ≤ (x : ℝ) ∧ t ≤ (y : ℝ)) := fun ⟨hx, hy⟩ => h (le_min hx hy)
      by_cases hx : t ≤ (x : ℝ)
      · have hy : ¬ t ≤ (y : ℝ) := fun hy => hnot ⟨hx, hy⟩
        simp [upperSet, h, hx, hy]
      · simp [upperSet, h, hx]
  simp_rw [heq]
  rw [lintegral_indicator measurableSet_Iic, setLIntegral_const,
    Measure.restrict_apply measurableSet_Iic]
  have hinter : Iic (min (x : ℝ) (y : ℝ)) ∩ Ioi (0 : ℝ) = Ioc 0 (min (x : ℝ) (y : ℝ)) := by
    ext t; simp [and_comm]
  rw [hinter, Real.volume_Ioc]
  simp

/-- `x ↦ √x` is in `L²(π)` when `∫⁻ x, x ∂π < ∞`. -/
private lemma memLp_sqrt (π : Measure ℝ≥0) (hm : (∫⁻ x, (x : ℝ≥0∞) ∂π) < ∞) :
    MemLp (fun x : ℝ≥0 => Real.sqrt (x : ℝ)) 2 π := by
  refine ⟨(Real.continuous_sqrt.comp NNReal.continuous_coe).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have h1 : (∫⁻ x, ‖Real.sqrt (x : ℝ)‖ₑ ^ (2 : ℝ) ∂π) = ∫⁻ x, (x : ℝ≥0∞) ∂π := by
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : Real.sqrt (x : ℝ) ^ (2 : ℝ) = (x : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt x.coe_nonneg]
    rw [hsq, ENNReal.ofReal_coe_nnreal]
  rw [h1]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hm.ne

/-- Joint integrability of `((t, (x, y)) ↦ 1_{t ≤ x} f x * 1_{t ≤ y} f y)` on `Ioi 0 × ℝ≥0 × ℝ≥0`. -/
private lemma integrable_triple (π : Measure ℝ≥0) [IsProbabilityMeasure π]
    (hm : (∫⁻ x, (x : ℝ≥0∞) ∂π) < ∞) (f : Lp ℝ 2 π) :
    Integrable
      (fun p : ℝ × (ℝ≥0 × ℝ≥0) =>
        ((upperSet p.1).indicator (1 : ℝ≥0 → ℝ) p.2.1 * f p.2.1) *
        ((upperSet p.1).indicator (1 : ℝ≥0 → ℝ) p.2.2 * f p.2.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (π.prod π)) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hmeas_ind1 : AEStronglyMeasurable
      (fun p : ℝ × (ℝ≥0 × ℝ≥0) => (upperSet p.1).indicator (1 : ℝ≥0 → ℝ) p.2.1)
      (μ.prod (π.prod π)) := by
    have heq : (fun p : ℝ × (ℝ≥0 × ℝ≥0) => (upperSet p.1).indicator (1 : ℝ≥0 → ℝ) p.2.1) =
        {p : ℝ × (ℝ≥0 × ℝ≥0) | p.1 ≤ (p.2.1 : ℝ)}.indicator (fun _ => (1 : ℝ)) := by
      funext p; by_cases h : p.1 ≤ (p.2.1 : ℝ) <;> simp [upperSet, h]
    rw [heq]
    have hms : MeasurableSet {p : ℝ × (ℝ≥0 × ℝ≥0) | p.1 ≤ (p.2.1 : ℝ)} :=
      isClosed_le continuous_fst (NNReal.continuous_coe.comp (continuous_fst.comp continuous_snd))
        |>.measurableSet
    exact (measurable_const.indicator hms).aestronglyMeasurable
  have hmeas_ind2 : AEStronglyMeasurable
      (fun p : ℝ × (ℝ≥0 × ℝ≥0) => (upperSet p.1).indicator (1 : ℝ≥0 → ℝ) p.2.2)
      (μ.prod (π.prod π)) := by
    have heq : (fun p : ℝ × (ℝ≥0 × ℝ≥0) => (upperSet p.1).indicator (1 : ℝ≥0 → ℝ) p.2.2) =
        {p : ℝ × (ℝ≥0 × ℝ≥0) | p.1 ≤ (p.2.2 : ℝ)}.indicator (fun _ => (1 : ℝ)) := by
      funext p; by_cases h : p.1 ≤ (p.2.2 : ℝ) <;> simp [upperSet, h]
    rw [heq]
    have hms : MeasurableSet {p : ℝ × (ℝ≥0 × ℝ≥0) | p.1 ≤ (p.2.2 : ℝ)} :=
      isClosed_le continuous_fst (NNReal.continuous_coe.comp (continuous_snd.comp continuous_snd))
        |>.measurableSet
    exact (measurable_const.indicator hms).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable f π := Lp.aestronglyMeasurable f
  have hmeas_f1 : AEStronglyMeasurable (fun p : ℝ × (ℝ≥0 × ℝ≥0) => f p.2.1) (μ.prod (π.prod π)) :=
    (hf_meas.comp_fst (ν := π)).comp_snd (μ := μ)
  have hmeas_f2 : AEStronglyMeasurable (fun p : ℝ × (ℝ≥0 × ℝ≥0) => f p.2.2) (μ.prod (π.prod π)) :=
    (hf_meas.comp_snd (μ := π)).comp_snd (μ := μ)
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × (ℝ≥0 × ℝ≥0) =>
        ((upperSet p.1).indicator (1 : ℝ≥0 → ℝ) p.2.1 * f p.2.1) *
        ((upperSet p.1).indicator (1 : ℝ≥0 → ℝ) p.2.2 * f p.2.2))
      (μ.prod (π.prod π)) :=
    (hmeas_ind1.mul hmeas_f1).mul (hmeas_ind2.mul hmeas_f2)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  -- Swap integrals via Tonelli: ∫⁻ (t, (x, y)) = ∫⁻ (x, y), ∫⁻ t
  rw [lintegral_prod_symm _ hmeas.enorm]
  have hinner : ∀ xy : ℝ≥0 × ℝ≥0,
      (∫⁻ t, ‖((upperSet t).indicator (1 : ℝ≥0 → ℝ) xy.1 * f xy.1) *
        ((upperSet t).indicator (1 : ℝ≥0 → ℝ) xy.2 * f xy.2)‖ₑ ∂μ) =
      ENNReal.ofReal (min (xy.1 : ℝ) (xy.2 : ℝ)) * ‖f xy.1‖ₑ * ‖f xy.2‖ₑ := by
    intro ⟨x, y⟩
    have h1 : ∀ t : ℝ,
        ‖((upperSet t).indicator (1 : ℝ≥0 → ℝ) x * f x) *
          ((upperSet t).indicator (1 : ℝ≥0 → ℝ) y * f y)‖ₑ =
        ENNReal.ofReal |(upperSet t).indicator (1 : ℝ≥0 → ℝ) x *
          (upperSet t).indicator (1 : ℝ≥0 → ℝ) y| * (‖f x‖ₑ * ‖f y‖ₑ) := fun t => by
      rw [← Real.enorm_eq_ofReal_abs, ← enorm_mul, ← enorm_mul]
      congr 1
      ring
    simp_rw [h1]
    rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
    rw [lintegral_indicator_min x y, mul_assoc]
  simp_rw [hinner]
  -- Bound min x y ≤ √x * √y
  have hsqrt_int : Integrable (fun x : ℝ≥0 => Real.sqrt (x : ℝ) * |f x|) π := by
    have h1 := memLp_sqrt π hm
    have h2 : MemLp (fun x => |f x|) 2 π := (Lp.memLp f).abs
    exact h1.integrable_mul h2
  have hlt : ∫⁻ x, ENNReal.ofReal (Real.sqrt (x : ℝ)) * ‖f x‖ₑ ∂π < ∞ := by
    have h2 : ∫⁻ x, ‖Real.sqrt (x : ℝ) * |f x|‖ₑ ∂π < ∞ := hsqrt_int.hasFiniteIntegral
    refine lt_of_eq_of_lt ?_ h2
    refine lintegral_congr fun x => ?_
    rw [enorm_mul, Real.enorm_eq_ofReal (Real.sqrt_nonneg _), Real.enorm_eq_ofReal (abs_nonneg _),
      ← Real.enorm_eq_ofReal_abs]
  calc
    ∫⁻ xy, ENNReal.ofReal (min (xy.1 : ℝ) (xy.2 : ℝ)) * ‖f xy.1‖ₑ * ‖f xy.2‖ₑ ∂(π.prod π)
        ≤ ∫⁻ xy, (ENNReal.ofReal (Real.sqrt (xy.1 : ℝ)) * ‖f xy.1‖ₑ) *
            (ENNReal.ofReal (Real.sqrt (xy.2 : ℝ)) * ‖f xy.2‖ₑ) ∂(π.prod π) := by
          refine lintegral_mono fun ⟨x, y⟩ => ?_
          have hmin : min (x : ℝ) (y : ℝ) ≤ Real.sqrt (x : ℝ) * Real.sqrt (y : ℝ) := by
            have hsq : (min (x : ℝ) (y : ℝ)) ^ 2 ≤ (Real.sqrt (x : ℝ) * Real.sqrt (y : ℝ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt x.coe_nonneg, Real.sq_sqrt y.coe_nonneg, sq]
              exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
                (le_min x.coe_nonneg y.coe_nonneg) x.coe_nonneg
            exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          calc
            ENNReal.ofReal (min (x : ℝ) (y : ℝ)) * ‖f x‖ₑ * ‖f y‖ₑ
                ≤ ENNReal.ofReal (Real.sqrt (x : ℝ) * Real.sqrt (y : ℝ)) * ‖f x‖ₑ * ‖f y‖ₑ := by
                  gcongr
            _ = (ENNReal.ofReal (Real.sqrt (x : ℝ)) * ‖f x‖ₑ) *
                  (ENNReal.ofReal (Real.sqrt (y : ℝ)) * ‖f y‖ₑ) := by
                  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; ring
    _ = (∫⁻ x, ENNReal.ofReal (Real.sqrt (x : ℝ)) * ‖f x‖ₑ ∂π) *
          (∫⁻ y, ENNReal.ofReal (Real.sqrt (y : ℝ)) * ‖f y‖ₑ ∂π) :=
          lintegral_prod_mul
            ((Real.continuous_sqrt.comp NNReal.continuous_coe).measurable.ennreal_ofReal.aemeasurable.mul
              hf_meas.enorm)
            ((Real.continuous_sqrt.comp NNReal.continuous_coe).measurable.ennreal_ofReal.aemeasurable.mul
              hf_meas.enorm)
    _ < ∞ := ENNReal.mul_lt_top hlt hlt

/-- Key Fubini identity: `kernelDiagonal π f = ∫ t in Ioi 0, ⟪indL2 π t, f⟫^2`. -/
private lemma kernelDiagonal_eq_integral_sq (π : Measure ℝ≥0) [IsProbabilityMeasure π]
    (hm : (∫⁻ x, (x : ℝ≥0∞) ∂π) < ∞) (f : Lp ℝ 2 π) :
    kernelDiagonal π f = ∫ t in Ioi (0 : ℝ), ⟪indL2 π t, f⟫ ^ 2 ∧
    Integrable (fun t => ⟪indL2 π t, f⟫ ^ 2) (volume.restrict (Ioi (0 : ℝ))) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hint := integrable_triple π hm f
  -- Integral over (x, y) for fixed t is ⟪indL2 π t, f⟫^2
  have hinner_xy : ∀ t : ℝ,
      (∫ xy : ℝ≥0 × ℝ≥0,
        ((upperSet t).indicator (1 : ℝ≥0 → ℝ) xy.1 * f xy.1) *
        ((upperSet t).indicator (1 : ℝ≥0 → ℝ) xy.2 * f xy.2) ∂(π.prod π)) =
      ⟪indL2 π t, f⟫ ^ 2 := fun t => by
    rw [integral_prod_mul (f := fun x => (upperSet t).indicator (1 : ℝ≥0 → ℝ) x * f x)
      (g := fun y => (upperSet t).indicator (1 : ℝ≥0 → ℝ) y * f y), inner_indL2, sq]
  have hint_t : Integrable (fun t => ⟪indL2 π t, f⟫ ^ 2) μ := by
    have := hint.integral_prod_left
    simpa only [hinner_xy] using this
  refine ⟨?_, hint_t⟩
  -- Swap μ and π.prod π
  have hswap := integral_integral_swap
    (f := fun t (xy : ℝ≥0 × ℝ≥0) =>
      ((upperSet t).indicator (1 : ℝ≥0 → ℝ) xy.1 * f xy.1) *
      ((upperSet t).indicator (1 : ℝ≥0 → ℝ) xy.2 * f xy.2)) hint
  simp_rw [hinner_xy] at hswap
  rw [hswap]
  -- Evaluate inner integral over t
  have hinner_t : ∀ xy : ℝ≥0 × ℝ≥0,
      (∫ t in Ioi (0 : ℝ), ((upperSet t).indicator (1 : ℝ≥0 → ℝ) xy.1 * f xy.1) *
        ((upperSet t).indicator (1 : ℝ≥0 → ℝ) xy.2 * f xy.2)) =
      f xy.1 * (min (xy.1 : ℝ) (xy.2 : ℝ) * f xy.2) := fun ⟨x, y⟩ => by
    have h1 : ∀ t : ℝ,
        ((upperSet t).indicator (1 : ℝ≥0 → ℝ) x * f x) *
        ((upperSet t).indicator (1 : ℝ≥0 → ℝ) y * f y) =
        ((upperSet t).indicator (1 : ℝ≥0 → ℝ) x * (upperSet t).indicator (1 : ℝ≥0 → ℝ) y) *
        (f x * f y) := fun t => by ring
    simp_rw [h1]
    rw [integral_mul_const, integral_indicator_min]
    ring
  simp_rw [hinner_t]
  -- Now use integral_prod on π.prod π
  have hint_xy : Integrable (fun xy : ℝ≥0 × ℝ≥0 => f xy.1 * (min (xy.1 : ℝ) (xy.2 : ℝ) * f xy.2))
      (π.prod π) := by
    have := hint.integral_prod_right
    simpa only [hinner_t] using this
  rw [integral_prod _ hint_xy]
  unfold kernelDiagonal
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [integral_const_mul]

/-- Layer cake identity: `∫⁻ t in Ioi 0, π (upperSet t) = ∫⁻ x, (x : ℝ≥0∞) ∂π`. -/
private lemma lintegral_upperSet_eq (π : Measure ℝ≥0) [IsProbabilityMeasure π] :
    ∫⁻ t in Ioi (0 : ℝ), π (upperSet t) = ∫⁻ x, (x : ℝ≥0∞) ∂π := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have h1 : ∀ t : ℝ, π (upperSet t) =
      ∫⁻ x : ℝ≥0, {p : ℝ × ℝ≥0 | p.1 ≤ (p.2 : ℝ)}.indicator (fun _ => (1 : ℝ≥0∞)) (t, x) ∂π := by
    intro t
    have heq : (fun x : ℝ≥0 => {p : ℝ × ℝ≥0 | p.1 ≤ (p.2 : ℝ)}.indicator (fun _ => (1 : ℝ≥0∞)) (t, x)) =
        (upperSet t).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext x; by_cases h : t ≤ (x : ℝ) <;> simp [upperSet, h]
    rw [heq, lintegral_indicator (measurableSet_upperSet t), setLIntegral_const, one_mul]
  simp_rw [h1]
  rw [lintegral_lintegral_swap
    (f := fun t x => {p : ℝ × ℝ≥0 | p.1 ≤ (p.2 : ℝ)}.indicator (fun _ => (1 : ℝ≥0∞)) (t, x))
    (measurable_const.indicator measurableSet_upperRel).aemeasurable]
  refine lintegral_congr fun x => ?_
  have heq : (fun t : ℝ => {p : ℝ × ℝ≥0 | p.1 ≤ (p.2 : ℝ)}.indicator (fun _ => (1 : ℝ≥0∞)) (t, x)) =
      (Iic (x : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext t; by_cases h : t ≤ (x : ℝ) <;> simp [h]
  rw [heq, lintegral_indicator measurableSet_Iic, setLIntegral_const, one_mul,
    Measure.restrict_apply measurableSet_Iic]
  have hinter : Iic (x : ℝ) ∩ Ioi (0 : ℝ) = Ioc 0 (x : ℝ) := by ext t; simp [and_comm]
  rw [hinter, Real.volume_Ioc]
  simp

theorem main_proof : type_of% @OMA.S_mo_314156.main := by
  intro π hprob hm ι b
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  -- Lp ℝ 2 π is separable (since ℝ≥0 is second-countable), so ι is countable
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  haveI : TopologicalSpace.SeparableSpace (Lp ℝ 2 π) := inferInstance
  have hι_cnt : Countable ι := by
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Lp ℝ 2 π)
    have hball : ∀ i : ι, ∃ d ∈ D, dist (b i) d < 1 / 2 := fun i => by
      have hne : (Metric.ball (b i) (1 / 2) ∩ D).Nonempty :=
        hD_dense.inter_open_nonempty _ Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))
      rcases hne with ⟨d, hdB, hdD⟩
      exact ⟨d, hdD, by rwa [dist_comm]⟩
    choose g hgD hgd using hball
    haveI : Countable D := hD_cnt.to_subtype
    refine Function.Injective.countable (f := fun i => (⟨g i, hgD i⟩ : D)) ?_
    intro i j hEq
    by_contra hne
    have hsq : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hne]
      norm_num
    have htri : dist (b i) (b j) ≤ dist (b i) (g i) + dist (g j) (b j) := by
      have hge : g i = g j := congrArg Subtype.val hEq
      rw [← hge]
      exact dist_triangle (b i) (g i) (b j)
    have h1 : dist (b i) (b j) < 1 := by
      have := hgd i
      have := hgd j
      rw [dist_comm] at this
      linarith
    nlinarith [dist_nonneg (x := b i) (y := b j)]
  -- Nonnegativity and ENNReal representation of each diagonal term
  have hdiag : ∀ i : ι,
      kernelDiagonal π (b i) = ∫ t in Ioi (0 : ℝ), ⟪indL2 π t, b i⟫ ^ 2 ∧
      Integrable (fun t => ⟪indL2 π t, b i⟫ ^ 2) μ := fun i =>
    kernelDiagonal_eq_integral_sq π hm (b i)
  have hnonneg : ∀ i : ι, 0 ≤ kernelDiagonal π (b i) := fun i => by
    rw [(hdiag i).1]
    exact integral_nonneg fun t => sq_nonneg _
  have hofReal : ∀ i : ι,
      ENNReal.ofReal (kernelDiagonal π (b i)) =
      ∫⁻ t, ENNReal.ofReal (⟪indL2 π t, b i⟫ ^ 2) ∂μ := fun i => by
    rw [(hdiag i).1]
    exact ofReal_integral_eq_lintegral_ofReal (hdiag i).2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  -- Tonelli + Parseval + Layer Cake
  have htsum_enn : (∑' i : ι, ENNReal.ofReal (kernelDiagonal π (b i))) =
      ∫⁻ x, (x : ℝ≥0∞) ∂π := by
    simp_rw [hofReal]
    rw [← lintegral_tsum fun i => (hdiag i).2.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    rw [← lintegral_upperSet_eq π]
    refine lintegral_congr fun t => ?_
    -- Parseval: ∑' i, ⟪indL2 π t, b i⟫^2 = ‖indL2 π t‖^2 = (π (upperSet t)).toReal
    have hparseval : HasSum (fun i : ι => ⟪indL2 π t, b i⟫ ^ 2) (‖indL2 π t‖ ^ 2) := by
      have h1 := b.hasSum_inner_mul_inner (indL2 π t) (indL2 π t)
      rw [real_inner_self_eq_norm_sq] at h1
      simpa only [real_inner_comm (b _), sq] using h1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hparseval.summable,
      hparseval.tsum_eq, norm_sq_indL2, ENNReal.ofReal_toReal (measure_ne_top π _)]
  -- Convert ENNReal tsum equality to real HasSum
  have hint_x : Integrable (fun x : ℝ≥0 => (x : ℝ)) π := by
    refine ⟨NNReal.continuous_coe.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (fun x : ℝ≥0 => ‖(x : ℝ)‖ₑ) = fun x : ℝ≥0 => (x : ℝ≥0∞) := by
      funext x; rw [Real.enorm_eq_ofReal x.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rw [heq]
    exact hm
  have hint_eq : ENNReal.ofReal (∫ x, (x : ℝ) ∂π) = ∫⁻ x, (x : ℝ≥0∞) ∂π := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_x (Filter.Eventually.of_forall fun x => x.coe_nonneg)]
    refine lintegral_congr fun x => ENNReal.ofReal_coe_nnreal
  have hsum_ne_top : (∑' i : ι, ENNReal.ofReal (kernelDiagonal π (b i))) ≠ ∞ := by
    rw [htsum_enn]; exact hm.ne
  have hsummable : Summable (fun i : ι => kernelDiagonal π (b i)) := by
    have h1 := ENNReal.summable_toReal hsum_ne_top
    simpa only [ENNReal.toReal_ofReal (hnonneg _)] using h1
  have htsum_real : (∑' i : ι, kernelDiagonal π (b i)) = ∫ x, (x : ℝ) ∂π := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg hnonneg hsummable
    rw [htsum_enn, ← hint_eq] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnonneg)
      (integral_nonneg fun x => x.coe_nonneg)).mp h1
  rw [← htsum_real]
  exact hsummable.hasSum

end OMA.S_mo_314156.Proof

theorem OMA.solution : type_of% @OMA.S_mo_314156.main :=
  OMA.S_mo_314156.Proof.main_proof
