import OMAReductions.R_mo_425917_R1

/-!
The even Beta factor can be realized by a probability law once its Taylor
series and all finite truncations of the associated moment sequence are known.
Compactness gives a law with all the moments simultaneously. On bounded
support, the factorial majorant justifies integrating its exponential series.

Credit: @para1lel. The even factor is from @artnoage's reduction (PR #172582).
-/

open Complex MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OMA.R_mo_425917_R1_H2_R1

private def OrderedZeros (a b : ℝ) (w : ℕ → ℂ) : Prop :=
  (∀ k, 0 < (w k).im) ∧ StrictMono (fun k => (w k).im) ∧
    ∀ z, 0 < z.im →
      ((∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂betaMeasure a b) = 0 ↔ ∃ k, w k = z)

private noncomputable def factor (w : ℕ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (z / 4) * ∏' j : ℕ, (1 - z / w (2 * j)) * (1 - z / starRingEnd ℂ (w (2 * j)))

private noncomputable def moment (w : ℕ → ℂ) (j : ℕ) : ℝ :=
  (iteratedDeriv j (factor w) 0).re

private theorem atomic_law {R : ℝ} {m : ℕ} (x : Fin m → Icc (-R) R) (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ μ : ProbabilityMeasure (Icc (-R) R), ∀ j : ℕ,
      (∫ y : Icc (-R) R, (y : ℝ)^j ∂μ.toMeasure) = ∑ i, p i * (x i : ℝ)^j := by
  let μ : Measure (Icc (-R) R) := ∑ i, ENNReal.ofReal (p i) • Measure.dirac (x i)
  have hm : μ univ = 1 := by
    simp only [μ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Set.mem_univ,
      Measure.dirac_apply_of_mem, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hs, ENNReal.ofReal_one]
  refine ⟨⟨μ, ⟨hm⟩⟩, fun j => ?_⟩
  change (∫ y : Icc (-R) R, (y : ℝ)^j ∂μ) = _
  rw [show μ = ∑ i, ENNReal.ofReal (p i) • Measure.dirac (x i) from rfl,
    integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private theorem all_moments {R : ℝ} (a : ℕ → ℝ)
    (finite : ∀ n : ℕ, ∃ (m : ℕ) (x : Fin m → Icc (-R) R) (p : Fin m → ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ j ≤ n, (∑ i, p i * (x i : ℝ)^j) = a j) :
    ∃ μ : ProbabilityMeasure (Icc (-R) R), ∀ j : ℕ,
      (∫ y : Icc (-R) R, (y : ℝ)^j ∂μ.toMeasure) = a j := by
  let _ : CompactSpace (Icc (-R) R) := isCompact_iff_compactSpace.mp isCompact_Icc
  let T (n : ℕ) := {μ : ProbabilityMeasure (Icc (-R) R) |
    ∀ j ≤ n, (∫ y : Icc (-R) R, (y : ℝ)^j ∂μ.toMeasure) = a j}
  have closed (n : ℕ) : IsClosed (T n) := by
    have eqSet : T n = ⋂ (j : ℕ) (_ : j ≤ n),
        {μ : ProbabilityMeasure (Icc (-R) R) | (∫ y : Icc (-R) R, (y : ℝ)^j ∂μ.toMeasure) = a j} := by
      ext μ
      simp [T]
    rw [eqSet]
    refine isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
    exact ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fun y : Icc (-R) R => (y : ℝ)^j, continuous_subtype_val.pow j⟩ : C(Icc (-R) R, ℝ))
  have inhabited (n : ℕ) : (T n).Nonempty := by
    obtain ⟨m, x, p, hp, hs, moments⟩ := finite n
    obtain ⟨μ, hμ⟩ := atomic_law x p hp hs
    exact ⟨μ, fun j hj => (hμ j).trans (moments j hj)⟩
  have nested (n : ℕ) : T (n + 1) ⊆ T n := fun _ h j hj => h j (hj.trans (Nat.le_succ n))
  obtain ⟨μ, hμ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    nested inhabited (closed 0).isCompact closed
  exact ⟨μ, fun j => mem_iInter.mp hμ j j le_rfl⟩

private theorem laplace_series {R : ℝ} (hR : 0 ≤ R) (μ : ProbabilityMeasure (Icc (-R) R)) (z : ℂ) :
    HasSum (fun j : ℕ => ((∫ y : Icc (-R) R, (y : ℝ)^j ∂μ.toMeasure : ℝ) : ℂ) *
      z^j / (j.factorial : ℂ)) (∫ y : Icc (-R) R, Complex.exp (z * (y : ℝ)) ∂μ.toMeasure) := by
  let f (j : ℕ) (y : Icc (-R) R) := (z * (y : ℝ))^j / (j.factorial : ℂ)
  let _ : CompactSpace (Icc (-R) R) := isCompact_iff_compactSpace.mp isCompact_Icc
  have cf (j : ℕ) : Continuous (f j) := by unfold f; fun_prop
  have hfi (j : ℕ) : Integrable (f j) μ.toMeasure :=
    (BoundedContinuousFunction.mkOfCompact ⟨f j, cf j⟩).integrable _
  have hb (j : ℕ) (y : Icc (-R) R) : ‖f j y‖ ≤ (‖z‖ * R)^j / (j.factorial : ℝ) := by
    have hy : |(y : ℝ)| ≤ R := abs_le.mpr y.property
    simp only [f, norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
    gcongr
  have hs : Summable (fun j => ∫ y, ‖f j y‖ ∂μ.toMeasure) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
      (Real.summable_pow_div_factorial (‖z‖ * R))
    intro j
    exact (integral_mono (hfi j).norm (integrable_const _) (hb j)).trans_eq (by simp)
  have he (y : Icc (-R) R) : (∑' j, f j y) = Complex.exp (z * (y : ℝ)) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hi (j : ℕ) : (∫ y, f j y ∂μ.toMeasure) =
      ((∫ y : Icc (-R) R, (y : ℝ)^j ∂μ.toMeasure : ℝ) : ℂ) * z^j / (j.factorial : ℂ) := by
    have ht : f j = fun y : Icc (-R) R =>
        (z^j / (j.factorial : ℂ)) * (((y : ℝ)^j : ℝ) : ℂ) := by
      funext y
      push_cast
      simp only [f, mul_pow]
      ring
    rw [ht, integral_const_mul, integral_complex_ofReal]
    ring
  simpa only [hi, he] using hasSum_integral_of_summable_integral_norm hfi hs

/-- The product is globally represented by its real Taylor moments. -/
def H1 : Prop := ∀ a b : ℝ, 1 ≤ a → a ≤ b → 1 < b → ∀ w, OrderedZeros a b w →
  ∀ z, HasSum (fun j : ℕ => (moment w j : ℂ) * z^j / (j.factorial : ℂ)) (factor w z)

/-- Every finite truncation of the Taylor moments is realized by a finite
probability distribution, with one compact interval for all truncations. -/
def H2 : Prop := ∀ a b : ℝ, 1 ≤ a → a ≤ b → 1 < b → ∀ w, OrderedZeros a b w →
  ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, ∃ (m : ℕ) (x : Fin m → Icc (-R) R) (p : Fin m → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ j ≤ n, (∑ i, p i * (x i : ℝ)^j) = moment w j

theorem main : H1 → H2 → OMA.R_mo_425917_R1.H2 := by
  intro series finite a b ha hab hb w him horder hzeros
  have hw : OrderedZeros a b w := ⟨him, horder, hzeros⟩
  obtain ⟨R, hR, hfinite⟩ := finite a b ha hab hb w hw
  obtain ⟨μ, hμ⟩ := all_moments (moment w) hfinite
  let ν : ProbabilityMeasure ℝ := μ.map (measurable_subtype_coe.aemeasurable :
    AEMeasurable (Subtype.val : Icc (-R) R → ℝ) μ.toMeasure)
  refine ⟨ν.toMeasure, inferInstance, fun z => ?_⟩
  change (∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂ν.toMeasure) = factor w z
  rw [show ν.toMeasure = μ.toMeasure.map (Subtype.val : Icc (-R) R → ℝ) from rfl,
    integral_map measurable_subtype_coe.aemeasurable (by fun_prop)]
  have hl := laplace_series hR μ z
  simp_rw [hμ] at hl
  exact hl.unique (series a b ha hab hb w hw z)

end OMA.R_mo_425917_R1_H2_R1
