import OMAStatements.S_mo_162758
import Mathlib

/-!
# Permuting a Gaussian eigenbasis need not restore absolute continuity

In each two-dimensional block the reference Gaussian has standard deviations
2^(-n) and 2^(-3n). Rotate the two axes by 45 degrees to obtain the second
eigenbasis. After any permutation, the two original coordinate projections
within a block have equal laws. For the reference Gaussian the threshold
2^(-2n) separates those projections asymptotically. Absolute continuity
would transfer both vanishing event probabilities, contradicting equality of
the permuted marginals.

The diagonal Gaussian is constructed from independent standard normals by
an absolutely convergent Hilbert-space series. Its linear projections are
identified by characteristic functions of finite sums. The positive diagonal
square root is a norm-convergent sum of weighted rank-one operators.
-/

namespace OMA.GaussianEigenbasis
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

private theorem transfer_small_events {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ν ≪ μ)
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (h0 : Tendsto (fun n => μ (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => ν (A n)) atTop (𝓝 0) := by
  have finite : ∫⁻ x, ν.rnDeriv μ x ∂μ ≠ ∞ :=
    (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top ν univ)).ne
  have hi := tendsto_setLIntegral_zero (s := A) finite h0
  convert hi using 1
  funext n
  rw [← withDensity_apply _ (hA n), Measure.withDensity_rnDeriv_eq ν μ h]

private theorem incompatible_marginals {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A B : ℕ → Set Ω)
    (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (ha : Tendsto (fun n => μ (A n)) atTop (𝓝 0))
    (hb : Tendsto (fun n => μ (B n)ᶜ) atTop (𝓝 0))
    (heq : ∀ n, ν (A n) = ν (B n)) : ¬ ν ≪ μ := by
  intro h
  have e := (transfer_small_events μ ν h A hA ha).add
    (transfer_small_events μ ν h (fun n => (B n)ᶜ) (fun n => (hB n).compl) hb)
  have one (n : ℕ) : ν (A n) + ν (B n)ᶜ = 1 := by
    rw [heq, measure_add_measure_compl (hB n), measure_univ]
  simp only [one, add_zero] at e
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds e)


section Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private theorem projection_law (μ : Measure E) [IsGaussian μ] (hm : ∫ x, x ∂μ = 0)
    (u : E) :
    μ.map (fun x => inner ℝ u x) =
      gaussianReal 0 (inner ℝ (covarianceOperator μ u) u).toNNReal := by
  let L : StrongDual ℝ E := innerSL ℝ u
  have m : ∫ x, L x ∂μ = 0 := by rw [IsGaussian.integral_dual (μ := μ) L, hm, map_zero]
  have v : variance L μ = inner ℝ (covarianceOperator μ u) u := by
    rw [variance_eq_integral (by fun_prop), m, covarianceOperator_inner (IsGaussian.memLp_two_id (μ := μ))]
    simp [L, pow_two]
  exact (IsGaussian.map_eq_gaussianReal (μ := μ) L).trans (by rw [m,v])

private theorem equal_rotated_projections (ν : Measure E) [IsGaussian ν]
    (hm : ∫ x, x ∂ν = 0) (u v : E) (t p q : ℝ)
    (hu : covarianceOperator ν u = p • u) (hv : covarianceOperator ν v = q • v)
    (orth : inner ℝ u v = 0) :
    ν.map (fun x => inner ℝ (t • (u + v)) x) =
      ν.map (fun x => inner ℝ (t • (u - v)) x) := by
  rw [projection_law ν hm, projection_law ν hm]
  have rev : inner ℝ v u = 0 := (real_inner_comm u v).trans orth
  simp [map_add, map_sub, hu, hv, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, orth, rev, mul_add]


private theorem rotated_test (ν : Measure E) [IsGaussian ν]
    (hm : ∫ x, x ∂ν = 0) (b : HilbertBasis (ℕ × Bool) ℝ E) (v : ℕ × Bool → ℝ)
    (hv : ∀ i, covarianceOperator ν (b i) = v i • b i)
    (σ : Equiv.Perm (ℕ × Bool)) (R : E ≃ₗᵢ[ℝ] E) (hR : ∀ i, R (b i) = b (σ i))
    (n : ℕ) (t δ : ℝ) (e f : E)
    (he : e = t • (b (n,false) + b (n,true)))
    (hf : f = t • (b (n,false) - b (n,true))) :
    ν.map R.symm {x | |inner ℝ e x| ≤ δ} = ν.map R.symm {x | |inner ℝ f x| ≤ δ} := by
  let S := {r : ℝ | |r| ≤ δ}
  have ms : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have eval (u : E) : ν.map R.symm {x | |inner ℝ u x| ≤ δ} =
      ν.map (fun x => inner ℝ (R u) x) S := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const),
      Measure.map_apply (by fun_prop) ms]
    congr 1
    ext x
    simp [S, R.inner_map_eq_flip]
  rw [eval, eval]
  have hne : σ (n,false) ≠ σ (n,true) := σ.injective.ne (by simp)
  have eqm := equal_rotated_projections ν hm _ _ t _ _ (hv (σ (n,false)))
    (hv (σ (n,true))) (b.orthonormal.inner_eq_zero hne)
  rw [he, hf]
  simpa only [map_smul, map_add, map_sub, hR] using congrArg (fun ρ : Measure ℝ => ρ S) eqm

end Gaussian

/-- Realize a centered Gaussian with the indicated paired variances in a Hilbert basis.
The two limits give the one-dimensional Gaussian small-ball and tail estimates. -/
private def DiagonalGaussianLaw : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (a : HilbertBasis (ℕ × Bool) ℝ E), ∃ μ : Measure E,
    OMA.S_mo_162758.CenteredNondegenerate μ ∧
    (∀ i : ℕ × Bool, covarianceOperator μ (a i) =
      ((1/2 : ℝ)^(if i.2 then 6*i.1 else 2*i.1)) • a i) ∧
    Tendsto (fun n : ℕ => μ {x | |inner ℝ (a (n,false)) x| ≤ (1/2:ℝ)^(2*n)}) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => μ {x | |inner ℝ (a (n,true)) x| ≤ (1/2:ℝ)^(2*n)}ᶜ) atTop (𝓝 0)

/-- Orthogonally rotate a Hilbert basis in disjoint two-dimensional planes.
The rotated basis vectors lie in the range of the positive diagonal square root. -/
private def RotatedBasis : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
    (_ : TopologicalSpace.SeparableSpace E) (_ : MeasurableSpace E) (_ : BorelSpace E)
    (a b : HilbertBasis (ℕ × Bool) ℝ E) (Q : E →L[ℝ] E),
    Q.IsPositive ∧
    (∀ i : ℕ × Bool, Q.comp Q (a i) = ((1/2 : ℝ)^(if i.2 then 6*i.1 else 2*i.1)) • a i) ∧
    (∀ i, b i ∈ Set.range Q) ∧
    ∀ n : ℕ, a (n,false) = (Real.sqrt 2)⁻¹ • (b (n,false) + b (n,true)) ∧
      a (n,true) = (Real.sqrt 2)⁻¹ • (b (n,false) - b (n,true))

private theorem obstruction : DiagonalGaussianLaw → RotatedBasis → type_of% @OMA.S_mo_162758.main := by
  intro realize geom
  obtain ⟨E, _, _, _, _, _, _, a, b, Q, pos, sq, rangeQ, rotate⟩ := geom
  obtain ⟨μ, hμ, diagμ, small, large⟩ := realize E a
  obtain ⟨ν, hν, diagν, _, _⟩ := realize E b
  let : IsGaussian μ := hμ.1
  let : IsGaussian ν := hν.1
  let v (i : ℕ × Bool) := (1/2 : ℝ)^(if i.2 then 6*i.1 else 2*i.1)
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    μ, ν, ℕ × Bool, a, b, v, Q, hμ, hν, pos, ?_, diagμ, diagν, rangeQ, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    have ha := (a.hasSum_repr x).mapL (Q.comp Q)
    have hb := (a.hasSum_repr x).mapL (covarianceOperator μ)
    simp only [map_smul, sq, diagμ] at ha hb
    exact ha.unique hb
  · rintro ⟨σ,R,hR,ac⟩
    let ρ := ν.map R.symm
    let : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map (by fun_prop)
    exact incompatible_marginals μ ρ _ _ (fun n => measurableSet_le (by fun_prop) (by fun_prop))
      (fun n => measurableSet_le (by fun_prop) (by fun_prop)) small large
      (fun n => rotated_test ν hν.2.1 b v diagν σ R hR n _ _ _ _ (rotate n).1 (rotate n).2) ac


open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

private theorem gaussian_series_law {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Z : ι → Ω → ℝ)
    (mZ : ∀ i, Measurable (Z i)) (law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (ind : iIndepFun Z P) (c : ι → ℝ) (hvar : Summable (fun i => c i ^ 2))
    {F : Ω → ℝ} (mF : AEMeasurable F P)
    (hF : ∀ᵐ ω ∂P, HasSum (fun i => c i * Z i ω) (F ω)) :
    P.map F = gaussianReal 0 (∑' i, c i ^ 2).toNNReal := by
  classical
  let U (i : ι) := fun ω => c i * Z i ω
  have meas (i : ι) : Measurable (U i) := measurable_const.mul (mZ i)
  have indep : iIndepFun U P := ind.comp (fun i x => c i * x) (by fun_prop)
  have lawU (i : ι) : P.map (U i) = gaussianReal 0 (c i ^ 2).toNNReal := by
    change P.map ((fun x => c i * x) ∘ Z i) = _
    rw [← Measure.map_map (by fun_prop) (mZ i), (law i).map_eq, gaussianReal_map_const_mul]
    rw [mul_zero, mul_one]
    congr 1
    ext
    simp [NNReal.mk, sq_nonneg] <;> rfl
  have finite_cf (s : Finset ι) (t : ℝ) :
      charFun (P.map (∑ i ∈ s, U i)) t =
        Complex.exp (-(↑(∑ i ∈ s, c i^2) : ℂ) * (t : ℂ)^2 / 2) := by
    have si : iIndepFun (s.restrict U) P := iIndepFun.precomp (g := ((↑) : s → ι)) Subtype.val_injective indep
    rw [iIndepFun.charFun_map_finsetSum_eq_prod (s := s) (X := U) (fun i _ => (meas i).aemeasurable)
      si]
    simp only [Finset.prod_apply, lawU, charFun_gaussianReal, Complex.ofReal_zero, mul_zero,
      zero_mul, zero_sub, Real.coe_toNNReal _ (sq_nonneg _), Complex.ofReal_pow]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    simp [Finset.sum_div, Finset.sum_mul, Finset.sum_neg_distrib, neg_div]
  obtain ⟨s, _, hs⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset ι)
  let A (n : ℕ) := ∑ i ∈ s n, U i
  have mA (n : ℕ) : Measurable (A n) := by
    rw [show A n = fun ω => ∑ i ∈ s n, U i ω by funext ω; simp [A]]
    exact Finset.measurable_sum (s n) (fun i _ => meas i)
  have conv : TendstoInDistribution A atTop F (fun _ => P) P :=
    tendstoInDistribution_of_ae_tendsto (fun n => (mA n).aemeasurable) mF (by
      filter_upwards [hF] with ω h
      simpa only [A,U,Finset.sum_apply, Function.comp_def] using h.comp hs)
  let : IsProbabilityMeasure (P.map F) := Measure.isProbabilityMeasure_map mF
  apply Measure.ext_of_charFun
  funext t
  have hc := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp conv.tendsto t
  change Tendsto (fun n => charFun (P.map (A n)) t) atTop (𝓝 (charFun (P.map F) t)) at hc
  simp only [A, finite_cf] at hc
  have cv := (Complex.continuous_ofReal.tendsto _).comp (hvar.hasSum.comp hs)
  have lim := ((cv.neg.mul_const ((t : ℂ)^2)).div_const 2).cexp
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Real.coe_toNNReal _ (tsum_nonneg fun i => sq_nonneg (c i))]
  convert tendsto_nhds_unique hc lim using 1 <;> ring


private theorem diagonal_gaussian {ι E : Type} [Countable ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (a : HilbertBasis ι ℝ E) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∀ i, w i ≤ 1)
    (sumw : Summable w) :
    ∃ μ : Measure E, IsGaussian μ ∧ (∫ x, x ∂μ) = 0 ∧
      (∀ i, covarianceOperator μ (a i) = w i ^ 2 • a i) ∧
      ∀ i, μ.map (fun x => inner ℝ (a i) x) = gaussianReal 0 (w i ^ 2).toNNReal := by
  classical
  let γ := gaussianReal 0 1
  obtain ⟨Ω, mΩ, P, Z, mZ, lawZ, ind, prob⟩ := exists_iid ι γ
  let Y (i : ι) (ω : Ω) := (w i * Z i ω) • a i
  let X (ω : Ω) := ∑' i, Y i ω
  have mY (i : ι) : Measurable (Y i) := (measurable_const.mul (mZ i)).smul measurable_const
  have mX : Measurable X := Measurable.tsum mY
  have intZ (i : ι) : Integrable (Z i) P :=
    ((lawZ i).identDistrib (HasLaw.id (μ := γ))).integrable_iff.mpr IsGaussian.integrable_id
  have intY (i : ι) : Integrable (Y i) P := ((intZ i).const_mul (w i)).smul_const _
  have eZ (i : ι) : ∫ ω, Z i ω ∂P = 0 := by simpa [γ] using (lawZ i).integral_eq
  have eY (i : ι) : ∫ ω, Y i ω ∂P = 0 := by
    simp [Y, integral_smul_const, integral_const_mul, eZ]
  have sY : Summable (fun i => ∫ ω, ‖Y i ω‖ ∂P) := by
    apply (sumw.mul_right (∫ x, ‖x‖ ∂γ)).congr
    intro i
    symm
    simp only [Y, norm_smul, norm_mul, Real.norm_of_nonneg (hw i).le,
      a.orthonormal.norm_eq_one, mul_one, integral_const_mul]
    rw [show (∫ ω, ‖Z i ω‖ ∂P) = ∫ x, ‖x‖ ∂γ from
      (lawZ i).integral_comp (f := fun x => ‖x‖) (by fun_prop)]
  have aeSum : ∀ᵐ ω ∂P, HasSum (fun i => Y i ω) (X ω) := by
    have L1 (i : ι) : eLpNorm (Y i) 1 P = ENNReal.ofReal (∫ ω, ‖Y i ω‖ ∂P) := by
      rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_norm_eq_lintegral_enorm (intY i)]
    have habs := summable_norm_of_tsum_eLpNorm_ne_top (μ := P) (f := Y) (p := 1) le_rfl
      (fun i => (mY i).aestronglyMeasurable) (by rw [funext L1]; exact sY.tsum_ofReal_ne_top)
    filter_upwards [habs] with ω h using h.of_norm.hasSum
  let μ := P.map X
  have proj (i : ι) : (fun ω => inner ℝ (a i) (X ω)) =ᵐ[P] fun ω => w i * Z i ω := by
    filter_upwards [aeSum] with ω h
    have he := (h.mapL (innerSL ℝ (a i))).tsum_eq
    change ∑' j, inner ℝ (a i) (Y j ω) = inner ℝ (a i) (X ω) at he
    rw [← he, tsum_eq_single i]
    · simp [Y, real_inner_smul_right, a.orthonormal.norm_eq_one]
    · intro j hj
      simp [Y, real_inner_smul_right, a.orthonormal.inner_eq_zero hj.symm]
  have hg : IsGaussian μ := by
    apply isGaussian_of_map_eq_gaussianReal
    intro L
    let c (i : ι) := w i * L (a i)
    have sc : Summable (fun i => c i ^ 2) := by
      apply Summable.of_norm_bounded (sumw.mul_right (‖L‖^2))
      intro i
      have hl : ‖L (a i)‖ ≤ ‖L‖ := by simpa [a.orthonormal.norm_eq_one] using L.le_opNorm (a i)
      have hl2 : L (a i)^2 ≤ ‖L‖^2 := by simpa [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hl 2
      have sqw : w i ^ 2 ≤ w i := by nlinarith [hw i, hw1 i]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp [c]
      rw [mul_pow]
      exact mul_le_mul sqw hl2 (sq_nonneg _) (hw i).le
    refine ⟨0, (∑' i, c i^2).toNNReal, ?_⟩
    change (P.map X).map L = _
    rw [Measure.map_map L.continuous.measurable mX]
    apply gaussian_series_law Z mZ lawZ ind c sc (L.continuous.measurable.comp mX).aemeasurable
    filter_upwards [aeSum] with ω h
    simpa [Y, c, mul_comm, mul_left_comm, mul_assoc, Function.comp_def] using h.mapL L
  let : IsGaussian μ := hg
  have mean : ∫ x, x ∂μ = 0 := by
    rw [show (∫ x, x ∂μ) = ∫ ω, X ω ∂P from integral_map mX.aemeasurable aestronglyMeasurable_id]
    exact (hasSum_integral_of_summable_integral_norm intY sY).unique (by simp [eY])
  refine ⟨μ, hg, mean, ?_, ?_⟩
  · intro i
    apply a.repr.injective
    apply lp.ext
    funext j
    rw [a.repr_apply_apply, a.repr_apply_apply, real_inner_comm (covarianceOperator μ (a i)) (a j),
      covarianceOperator_inner (IsGaussian.memLp_two_id (μ := μ)), real_inner_smul_right]
    rw [show (∫ x, inner ℝ (a i) x * inner ℝ (a j) x ∂μ) =
      ∫ ω, inner ℝ (a i) (X ω) * inner ℝ (a j) (X ω) ∂P from
        integral_map mX.aemeasurable (by fun_prop)]
    have coordprod : (fun ω => inner ℝ (a i) (X ω) * inner ℝ (a j) (X ω)) =ᵐ[P]
        (fun ω => (w i * Z i ω) * (w j * Z j ω)) := (proj i).mul (proj j)
    rw [integral_congr_ae coordprod]
    have factor : (fun ω => (w i * Z i ω) * (w j * Z j ω)) =
        fun ω => (w i*w j) * (Z i ω * Z j ω) := by funext ω; ring
    rw [factor, integral_const_mul]
    by_cases h : i = j
    · subst j
      have moment : ∫ z, z^2 ∂γ = 1 := by
        have e := variance_fun_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral (by fun_prop)] at e
        simpa [γ] using e
      have id2 := (lawZ i).integral_comp (f := fun z => z^2) (by fun_prop)
      simp only [Function.comp_apply] at id2
      simp [← sq, id2, moment, a.orthonormal.norm_eq_one]
    · have zero : ∫ ω, Z i ω * Z j ω ∂P = 0 := by
        simpa [eZ, Pi.mul_apply] using (ind.indepFun h).integral_mul_eq_mul_integral
          (mZ i).aestronglyMeasurable (mZ j).aestronglyMeasurable
      rw [zero, a.orthonormal.inner_eq_zero (Ne.symm h)]
      ring
  · intro i
    change (P.map X).map (fun x => inner ℝ (a i) x) = _
    rw [Measure.map_map (by fun_prop) mX]
    change P.map (fun ω => inner ℝ (a i) (X ω)) = _
    rw [Measure.map_congr (proj i)]
    change P.map ((fun z => w i * z) ∘ Z i) = _
    rw [← Measure.map_map (by fun_prop) (mZ i), (lawZ i).map_eq]
    rw [show γ = gaussianReal 0 1 from rfl, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [NNReal.mk, sq_nonneg] <;> rfl


private theorem dyadic_normal_limits :
    let γ := gaussianReal 0 1
    Tendsto (fun n : ℕ => γ {x : ℝ | |x| ≤ (1/2 : ℝ)^n}) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => γ {x : ℝ | |x| ≤ (2 : ℝ)^n}ᶜ) atTop (𝓝 0) := by
  let γ := gaussianReal 0 1
  let : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  let A (n : ℕ) := {x : ℝ | |x| ≤ (1/2 : ℝ)^n}
  let B (n : ℕ) := {x : ℝ | |x| ≤ (2 : ℝ)^n}ᶜ
  have ma (n : ℕ) : MeasurableSet (A n) := measurableSet_le (by fun_prop) measurable_const
  have mb (n : ℕ) : MeasurableSet (B n) := (measurableSet_le (by fun_prop) measurable_const).compl
  have ha : Antitone A := fun i j hij x hx =>
    le_trans (show |x| ≤ (1/2:ℝ)^j from hx) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij)
  have hb : Antitone B := by
    intro i j hij x hx h
    exact hx (h.trans (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hij))
  have ia : (⋂ n, A n) = {0} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_singleton_iff, A, Set.mem_ofPred_eq]
    constructor
    · intro h
      have l := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
      exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds l h)
    · rintro rfl n
      simpa using (pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) n)
  have ib : (⋂ n, B n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |x| (by norm_num : 1 < (2:ℝ))
    exact (Set.mem_iInter.mp h n) hn.le
  constructor
  · simpa only [ia, measure_singleton, Function.comp_def, A, γ] using
      tendsto_measure_iInter_atTop (μ := γ) (fun n => (ma n).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  · simpa only [ib, measure_empty, Function.comp_def, B, γ] using
      tendsto_measure_iInter_atTop (μ := γ) (fun n => (mb n).nullMeasurableSet) hb ⟨0, measure_ne_top _ _⟩

private theorem normal_scale_measure (c d : ℝ) (hc : 0 < c) :
    (gaussianReal 0 (c ^ 2).toNNReal) {x : ℝ | |x| ≤ c*d} =
      (gaussianReal 0 1) {x : ℝ | |x| ≤ d} := by
  have mapc : (gaussianReal 0 1).map (fun x => c*x) = gaussianReal 0 (c^2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [NNReal.mk, sq_nonneg] <;> rfl
  rw [← mapc, Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  congr 1
  ext x
  simp [abs_mul, abs_of_pos hc, hc]


private theorem realizeGaussian : DiagonalGaussianLaw := by
  intro E _ _ _ _ _ _ a
  classical
  let r : ℝ := 1/2
  let w (i : ℕ × Bool) := r ^ (if i.2 then 3*i.1 else i.1)
  have hr : 0 < r := by norm_num [r]
  have hr1 : r ≤ 1 := by norm_num [r]
  have hw (i : ℕ × Bool) : 0 < w i := pow_pos hr _
  have hle (i : ℕ × Bool) : w i ≤ 1 := pow_le_one₀ hr.le hr1
  have sw : Summable w := by
    rw [summable_prod_of_nonneg (fun i => (hw i).le)]
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    have s1 := summable_geometric_of_norm_lt_one (by norm_num [r] : ‖r‖ < 1)
    have s3 := summable_geometric_of_norm_lt_one (by norm_num [r] : ‖r^3‖ < 1)
    simpa only [tsum_fintype, Fintype.sum_bool, w, Bool.false_eq_true, ↓reduceIte, pow_mul] using s3.add s1
  obtain ⟨μ,hg,hm,diag,law⟩ := diagonal_gaussian a w hw hle sw
  let : IsGaussian μ := hg
  have inj : Function.Injective (covarianceOperator μ) := by
    intro x y hxy
    apply a.repr.injective
    apply lp.ext
    funext i
    rw [a.repr_apply_apply, a.repr_apply_apply]
    have sym := (isPositive_covarianceOperator (μ := μ)).isSymmetric
    have he : inner ℝ (covarianceOperator μ (a i)) x =
        inner ℝ (covarianceOperator μ (a i)) y := by
      rw [show inner ℝ (covarianceOperator μ (a i)) x = inner ℝ (a i) (covarianceOperator μ x)
          from sym _ _, hxy]
      exact (sym (a i) y).symm
    rw [diag, real_inner_smul_left, real_inner_smul_left] at he
    exact mul_left_cancel₀ (pow_ne_zero 2 (hw i).ne') he
  refine ⟨μ, ⟨hg,hm,inj⟩, ?_, ?_, ?_⟩
  · rintro ⟨n,j⟩
    rw [diag]
    cases j <;> simp only [w,r,Bool.false_eq_true,↓reduceIte, ← pow_mul] <;> congr 2 <;> omega
  · have eq (n : ℕ) : μ {x | |inner ℝ (a (n,false)) x| ≤ r^(2*n)} =
        (gaussianReal 0 1) {z : ℝ | |z| ≤ r^n} := by
      change μ ((fun x => inner ℝ (a (n,false)) x) ⁻¹' {z : ℝ | |z| ≤ r^(2*n)}) = _
      rw [← Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const), law]
      change (gaussianReal 0 ((r^n)^2).toNNReal) _ = _
      rw [show 2*n = n+n by omega, pow_add]
      exact normal_scale_measure _ _ (pow_pos hr _)
    simpa only [r, eq] using dyadic_normal_limits.1
  · have eq (n : ℕ) : μ {x | |inner ℝ (a (n,true)) x| ≤ r^(2*n)}ᶜ =
        (gaussianReal 0 1) {z : ℝ | |z| ≤ (2:ℝ)^n}ᶜ := by
      have ms : MeasurableSet {x : E | |inner ℝ (a (n,true)) x| ≤ r^(2*n)} :=
        measurableSet_le (by fun_prop) measurable_const
      rw [measure_compl ms (measure_ne_top _ _), measure_compl (measurableSet_le (by fun_prop) measurable_const)
        (measure_ne_top _ _), measure_univ, measure_univ]
      congr 1
      change μ ((fun x => inner ℝ (a (n,true)) x) ⁻¹' {z : ℝ | |z| ≤ r^(2*n)}) = _
      rw [← Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const), law]
      change (gaussianReal 0 ((r^(3*n))^2).toNNReal) _ = _
      have power : r^(2*n) = r^(3*n) * (2:ℝ)^n := by
        rw [pow_mul, pow_mul, ← mul_pow]
        norm_num [r]
      rw [power]
      exact normal_scale_measure _ _ (pow_pos hr _)
    simpa only [r, eq] using dyadic_normal_limits.2

open Submodule Set
open scoped Topology

private theorem rotated_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : HilbertBasis (ℕ × Bool) ℝ E) :
    ∃ b : HilbertBasis (ℕ × Bool) ℝ E, ∀ n : ℕ,
      a (n,false) = (Real.sqrt 2)⁻¹ • (b (n,false) + b (n,true)) ∧
      a (n,true) = (Real.sqrt 2)⁻¹ • (b (n,false) - b (n,true)) := by
  classical
  let r : ℝ := (Real.sqrt 2)⁻¹
  have rr : r*r = 1/2 := by
    dsimp [r]
    rw [← mul_inv_rev, ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  let w (i : ℕ × Bool) : E := if i.2 then r • (a (i.1,false) - a (i.1,true))
                                else r • (a (i.1,false) + a (i.1,true))
  have ortho : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, u⟩ ⟨j, v⟩
    have base := orthonormal_iff_ite.mp a.orthonormal
    by_cases hij : i = j
    · subst j
      cases u <;> cases v <;>
        simp only [w, Bool.false_eq_true, ↓reduceIte, real_inner_smul_left,
          real_inner_smul_right, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right, base, Prod.mk.injEq, true_and, Bool.true_eq_false] <;>
        norm_num <;> nlinarith [rr]
    · cases u <;> cases v <;> simp [w, real_inner_smul_left, real_inner_smul_right,
        inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, base, hij]
  have inverse (i : ℕ) :
      a (i,false) = r • (w (i,false) + w (i,true)) ∧
      a (i,true) = r • (w (i,false) - w (i,true)) := by
    constructor <;> simp only [w, Bool.false_eq_true, ↓reduceIte, smul_add, smul_sub,
      smul_smul, rr] <;> module
  have sp : ⊤ ≤ (span ℝ (Set.range w)).topologicalClosure := by
    rw [← a.dense_span]
    apply Submodule.topologicalClosure_mono
    apply span_le.mpr
    rintro _ ⟨⟨i, s⟩,rfl⟩
    have hm (j : ℕ × Bool) := subset_span (R := ℝ) (Set.mem_range_self (f := w) j)
    cases s
    · rw [(inverse i).1]
      exact smul_mem _ _ (add_mem (hm _) (hm _))
    · rw [(inverse i).2]
      exact smul_mem _ _ (sub_mem (hm _) (hm _))
  refine ⟨HilbertBasis.mk ortho sp, ?_⟩
  simpa only [HilbertBasis.coe_mk] using inverse

open InnerProductSpace
open scoped Topology
private theorem diagonal_sqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : HilbertBasis (ℕ × Bool) ℝ E) :
    ∃ Q : E →L[ℝ] E, Q.IsPositive ∧ ∀ i : ℕ × Bool,
      Q (a i) = ((1/2 : ℝ)^(if i.2 then 3*i.1 else i.1)) • a i := by
  classical
  let r : ℝ := 1/2
  let w (i : ℕ × Bool) := r ^ (if i.2 then 3*i.1 else i.1)
  let P (i : ℕ × Bool) := rankOne ℝ (a i) (a i)
  let T (n : ℕ) := w (n,false) • P (n,false) + w (n,true) • P (n,true)
  have hr : 0 ≤ r := by norm_num [r]
  have s (j : Bool) : Summable (fun n : ℕ => w (n,j) • P (n,j)) := by
    apply Summable.of_norm_bounded (g := fun n : ℕ => w (n,j))
    · cases j
      · exact summable_geometric_of_norm_lt_one (by norm_num [r])
      · simpa only [w, ↓reduceIte, pow_mul] using
          (summable_geometric_of_norm_lt_one (by norm_num [r] : ‖r^3‖ < 1))
    · intro n
      have pos : 0 ≤ w (n,j) := pow_nonneg hr _
      simp [norm_smul, P, norm_rankOne, a.orthonormal.norm_eq_one, Real.norm_of_nonneg pos]
  have st : Summable T := (s false).add (s true)
  refine ⟨∑' n, T n, ?_, ?_⟩
  · have pos (i : ℕ × Bool) : (w i • P i).IsPositive :=
      (isPositive_rankOne_self _).smul_of_nonneg (pow_nonneg hr _)
    have hs (s : Finset ℕ) : (∑ n ∈ s, T n).IsPositive :=
      ContinuousLinearMap.isPositive_sum s fun n _ => (pos _).add (pos _)
    rw [ContinuousLinearMap.isPositive_iff]
    constructor
    · intro x y
      have closed : IsClosed {S : E →L[ℝ] E | inner ℝ (S x) y = inner ℝ x (S y)} :=
        isClosed_eq (by fun_prop) (by fun_prop)
      exact closed.mem_of_tendsto st.hasSum (.of_forall fun s => (hs s).isSymmetric x y)
    · intro x
      have closed : IsClosed {S : E →L[ℝ] E | 0 ≤ inner ℝ (S x) x} :=
        isClosed_le continuous_const (by fun_prop)
      exact closed.mem_of_tendsto st.hasSum (.of_forall fun s =>
        ((ContinuousLinearMap.isPositive_iff _).mp (hs s)).2 x)
  · intro i
    have eval := st.hasSum.mapL (ContinuousLinearMap.apply ℝ E (a i))
    change HasSum (fun n => T n (a i)) ((∑' n, T n) (a i)) at eval
    rw [← eval.tsum_eq, tsum_eq_single i.1]
    · rcases i with ⟨k,j⟩
      cases j <;> simp [T, P, rankOne_apply, orthonormal_iff_ite.mp a.orthonormal, w, r, a.orthonormal.norm_eq_one]
    · intro n hn
      rcases i with ⟨k,j⟩
      cases j <;> simp [T, P, rankOne_apply, orthonormal_iff_ite.mp a.orthonormal, hn]

private theorem constructBasis : RotatedBasis := by
  classical
  let E := lp (fun _ : ℕ × Bool => ℝ) 2
  let a : HilbertBasis (ℕ × Bool) ℝ E := ⟨LinearIsometryEquiv.refl ℝ E⟩
  letI : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : TopologicalSpace.SeparableSpace E := by
    apply TopologicalSpace.isSeparable_univ_iff.mp
    have hd := congrArg (fun M : Submodule ℝ E => (M : Set E)) a.dense_span
    change closure (Submodule.span ℝ (Set.range a) : Set E) = Set.univ at hd
    rw [← hd]
    exact (Set.countable_range a).isSeparable.span.closure
  obtain ⟨b, rot⟩ := rotated_basis a
  obtain ⟨Q, pos, diag⟩ := diagonal_sqrt a
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, a, b, Q, pos, ?_, ?_, rot⟩
  · rintro ⟨n,j⟩
    rw [ContinuousLinearMap.comp_apply, diag, map_smul, diag, smul_smul, ← pow_add]
    cases j <;> congr 2 <;> simp <;> omega
  · have mem (i : ℕ × Bool) : a i ∈ Q.range := by
      let c : ℝ := (1/2 : ℝ)^(if i.2 then 3*i.1 else i.1)
      have hc : c ≠ 0 := pow_ne_zero _ (by norm_num)
      refine ⟨c⁻¹ • a i, ?_⟩
      change Q (c⁻¹ • a i) = a i
      rw [map_smul, diag, smul_smul]
      change (c⁻¹*c) • a i = a i
      simp [hc]
    rintro ⟨n,j⟩
    have he := rot n
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
      rw [← mul_inv_rev, ← sq, Real.sq_sqrt (by norm_num)]
      norm_num
    have h0 : b (n,false) = (Real.sqrt 2)⁻¹ • (a (n,false) + a (n,true)) := by
      rw [he.1, he.2]
      simp only [smul_add, smul_sub, smul_smul, hr]
      module
    have h1 : b (n,true) = (Real.sqrt 2)⁻¹ • (a (n,false) - a (n,true)) := by
      rw [he.1, he.2]
      simp only [smul_add, smul_sub, smul_smul, hr]
      module
    change b (n,j) ∈ Q.range
    cases j
    · rw [h0]
      exact smul_mem _ _ (add_mem (mem _) (mem _))
    · rw [h1]
      exact smul_mem _ _ (sub_mem (mem _) (mem _))

end OMA.GaussianEigenbasis

open OMA.GaussianEigenbasis in
theorem OMA.solution : type_of% @OMA.S_mo_162758.main :=
  obstruction realizeGaussian constructBasis
