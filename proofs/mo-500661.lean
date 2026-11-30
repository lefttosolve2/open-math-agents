import OMAStatements.S_mo_500661

/-!
# Proof of `mo-500661`: Weak convergence of measures in Hilbert space and convergence of norms

Let `b : HilbertBasis w ℝ H` be a Hilbert basis of the separable infinite-dimensional Hilbert
space `H`. Since `H` is separable and orthonormal vectors are at distance `√2`, `w` is countable
(and nonempty because `¬ FiniteDimensional ℝ H`), so `w` is enumerated by some surjective
`e : ℕ → w`.

For `n : ℕ`, set `s_n = (Finset.range n).image e` and define the bounded weakly continuous
approximation `ψ_n(x) = min (√(∑ i ∈ s_n, ⟪b i, x⟫^2)) n`.
- By Bessel's inequality, `0 ≤ ψ_n(x) ≤ ‖x‖`.
- By Parseval's identity, `ψ_n(x) → ‖x‖` pointwise, so by dominated convergence
  `∫ (‖x‖ - ψ_n(x)) ∂μ → 0`.
- Given `g : BoundedContinuousFunction ℝ ℝ` (`‖g‖ < C`) and `ε > 0`, choose `R` large, a uniform
  continuity modulus `η > 0` of `g` on `[0, R + 1]` for `ε / 12`, and `n ≥ R + 1` with
  `∫ (‖x‖ - ψ_n) ∂μ < η ε / (24 C)`.
- The pointwise bound
    `|g ‖x‖ - g (ψ_n x)| ≤ ε / 12 + (2 C / R) * ‖x‖ + (2 C / η) * (‖x‖ - ψ_n x)`
  integrated against `μ` and `μs a`, combined with `h1` applied to `ψ_n` and `g ∘ ψ_n` and `h2`,
  yields `|∫ g ‖x‖ ∂(μs a) - ∫ g ‖x‖ ∂μ| < ε` eventually.
-/

open MeasureTheory Filter Topology
open scoped Classical

namespace OMA.Mo500661Proof

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma countable_of_orthonormal [TopologicalSpace.SeparableSpace H]
    {w : Set H} (hw : Orthonormal ℝ ((↑) : w → H)) : Countable w := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hpick : ∀ x : w, ∃ d : D, dist x.1 d.1 < 1 / 2 := by
    intro x
    obtain ⟨d, hdD, hdist⟩ := Metric.mem_closure_iff.mp (hD_dense x.1) (1 / 2) (by norm_num)
    exact ⟨⟨d, hdD⟩, hdist⟩
  choose f hf using hpick
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have horth : dist x.1 y.1 = Real.sqrt 2 := by
      rw [dist_eq_norm]
      have hsq : ‖x.1 - y.1‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, hw.1 x, hw.1 y, hw.2 hne]
        ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    have htri : dist x.1 y.1 ≤ dist x.1 (f x).1 + dist y.1 (f y).1 := by
      rw [hxy]
      exact dist_triangle_right x.1 y.1 (f y).1
    have h1 : Real.sqrt 2 < 1 := by linarith [hf x, hf y]
    have h2 : (1 : ℝ) < Real.sqrt 2 := by
      have : (1 : ℝ) = Real.sqrt 1 := by simp
      rw [this]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have : Countable D := hD_cnt.to_subtype
  exact Function.Injective.countable hinj

private lemma nonempty_of_not_finiteDimensional
    (hH : ¬ FiniteDimensional ℝ H) {w : Set H} (b : HilbertBasis w ℝ H) : Nonempty w := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  apply hH
  have hsub : Subsingleton H := by
    refine ⟨fun x y => ?_⟩
    apply b.repr.injective
    ext i
    exact (hne.false i).elim
  infer_instance

private lemma continuous_inner_weak (v : H) :
    Continuous (fun x : WeakSpace ℝ H => inner ℝ v ((toWeakSpace ℝ H).symm x)) :=
  WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ v)

private noncomputable def approxNorm {w : Type*} (b : HilbertBasis w ℝ H)
    (s : Finset w) (M : ℝ) : BoundedContinuousFunction (WeakSpace ℝ H) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (Real.sqrt (∑ i ∈ s, inner ℝ (b i) ((toWeakSpace ℝ H).symm x) ^ 2)) M,
      Continuous.min
        (Real.continuous_sqrt.comp (continuous_finset_sum s fun i _ =>
          (continuous_inner_weak (b i)).pow 2))
        continuous_const⟩
    (max M 0)
    (fun x y => by
      dsimp only [ContinuousMap.coe_mk]
      by_cases hM : 0 ≤ M
      · have hx0 : 0 ≤ min (Real.sqrt (∑ i ∈ s, inner ℝ (b i) ((toWeakSpace ℝ H).symm x) ^ 2)) M :=
          le_min (Real.sqrt_nonneg _) hM
        have hx1 : min (Real.sqrt (∑ i ∈ s, inner ℝ (b i) ((toWeakSpace ℝ H).symm x) ^ 2)) M ≤ M :=
          min_le_right _ _
        have hy0 : 0 ≤ min (Real.sqrt (∑ i ∈ s, inner ℝ (b i) ((toWeakSpace ℝ H).symm y) ^ 2)) M :=
          le_min (Real.sqrt_nonneg _) hM
        have hy1 : min (Real.sqrt (∑ i ∈ s, inner ℝ (b i) ((toWeakSpace ℝ H).symm y) ^ 2)) M ≤ M :=
          min_le_right _ _
        rw [Real.dist_eq, abs_sub_le_iff, max_eq_left hM]
        constructor <;> linarith
      · have hx : min (Real.sqrt (∑ i ∈ s, inner ℝ (b i) ((toWeakSpace ℝ H).symm x) ^ 2)) M = M :=
          min_eq_right (le_trans (le_of_not_ge hM) (Real.sqrt_nonneg _))
        have hy : min (Real.sqrt (∑ i ∈ s, inner ℝ (b i) ((toWeakSpace ℝ H).symm y) ^ 2)) M = M :=
          min_eq_right (le_trans (le_of_not_ge hM) (Real.sqrt_nonneg _))
        rw [hx, hy, dist_self]
        exact le_max_right M 0)

private lemma approxNorm_apply {w : Type*} (b : HilbertBasis w ℝ H)
    (s : Finset w) (M : ℝ) (x : H) :
    approxNorm b s M (toWeakSpace ℝ H x) =
      min (Real.sqrt (∑ i ∈ s, inner ℝ (b i) x ^ 2)) M := by
  rfl

private lemma approxNorm_nonneg {w : Type*} (b : HilbertBasis w ℝ H)
    (s : Finset w) {M : ℝ} (hM : 0 ≤ M) (x : H) :
    0 ≤ approxNorm b s M (toWeakSpace ℝ H x) := by
  rw [approxNorm_apply]
  exact le_min (Real.sqrt_nonneg _) hM

private lemma approxNorm_le_norm {w : Type*} (b : HilbertBasis w ℝ H)
    (s : Finset w) (M : ℝ) (x : H) :
    approxNorm b s M (toWeakSpace ℝ H x) ≤ ‖x‖ := by
  rw [approxNorm_apply]
  refine le_trans (min_le_left _ _) ?_
  rw [Real.sqrt_le_iff]
  refine ⟨norm_nonneg x, ?_⟩
  have hbess := b.orthonormal.sum_inner_products_le (s := s) x
  simpa [Real.norm_eq_abs, sq_abs] using hbess

private lemma tendsto_approxNorm {w : Type*} (b : HilbertBasis w ℝ H)
    (e : ℕ → w) (he : Function.Surjective e) (x : H) :
    Tendsto (fun n : ℕ =>
      approxNorm b ((Finset.range n).image e) (n : ℝ) (toWeakSpace ℝ H x))
      atTop (𝓝 ‖x‖) := by
  have htwo : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
  have hnorm_sq : ‖x‖ ^ 2 = ∑' i : w, inner ℝ (b i) x ^ 2 := by
    have h1 : ‖b.repr x‖ ^ (2 : ENNReal).toReal = ∑' i : w, ‖b.repr x i‖ ^ (2 : ENNReal).toReal :=
      lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (b.repr x)
    simp only [htwo, Real.rpow_two, b.repr.norm_map, b.repr_apply_apply,
      Real.norm_eq_abs, sq_abs] at h1
    exact h1
  have hsum : Summable (fun i : w => inner ℝ (b i) x ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (b.repr x).2
    simpa [htwo, b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using h
  have htend_sq : Tendsto (fun n : ℕ => ∑ i ∈ (Finset.range n).image e, inner ℝ (b i) x ^ 2)
      atTop (𝓝 (‖x‖ ^ 2)) := by
    rw [hnorm_sq, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hsum.hasSum ε hε
    have hex : ∀ i : F, ∃ k : ℕ, e k = i.1 := fun i => he i.1
    choose kfun hkfun using hex
    let N : ℕ := (Finset.univ : Finset F).sup kfun + 1
    refine ⟨N, fun n hn => ?_⟩
    have hFsub : F ⊆ (Finset.range n).image e := by
      intro i hiF
      refine Finset.mem_image.mpr ⟨kfun ⟨i, hiF⟩, ?_, hkfun ⟨i, hiF⟩⟩
      rw [Finset.mem_range]
      have hle : kfun ⟨i, hiF⟩ ≤ (Finset.univ : Finset F).sup kfun :=
        Finset.le_sup (f := kfun) (Finset.mem_univ (⟨i, hiF⟩ : F))
      omega
    exact hF _ hFsub
  have htend_sqrt :
      Tendsto (fun n : ℕ => Real.sqrt (∑ i ∈ (Finset.range n).image e, inner ℝ (b i) x ^ 2))
        atTop (𝓝 ‖x‖) := by
    have h := (Real.continuous_sqrt.tendsto (‖x‖ ^ 2)).comp htend_sq
    rw [Real.sqrt_sq (norm_nonneg x)] at h
    exact h
  refine Tendsto.congr' ?_ htend_sqrt
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  rw [approxNorm_apply]
  have hle_norm : Real.sqrt (∑ i ∈ (Finset.range n).image e, inner ℝ (b i) x ^ 2) ≤ ‖x‖ := by
    rw [Real.sqrt_le_iff]
    refine ⟨norm_nonneg x, ?_⟩
    have hbess := b.orthonormal.sum_inner_products_le (s := (Finset.range n).image e) x
    simpa [Real.norm_eq_abs, sq_abs] using hbess
  have hn_cast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (min_eq_left (by linarith)).symm

private lemma pointwise_g_diff_bound (g : BoundedContinuousFunction ℝ ℝ)
    {C R η ε : ℝ} (hC : ∀ t, |g t| ≤ C) (hC0 : 0 < C) (hR0 : 0 < R) (hη0 : 0 < η)
    (hε0 : 0 < ε)
    (huc : ∀ u ∈ Set.Icc (0 : ℝ) (R + 1), ∀ v ∈ Set.Icc (0 : ℝ) (R + 1),
      |u - v| < η → |g u - g v| < ε / 12)
    {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    |g a - g b| ≤ ε / 12 + (2 * C / R) * a + (2 * C / η) * (a - b) := by
  have ha0 : 0 ≤ a := le_trans hb0 hba
  have hdiff0 : 0 ≤ a - b := sub_nonneg.mpr hba
  have habs_le : |g a - g b| ≤ 2 * C := by
    calc |g a - g b| ≤ |g a| + |g b| := abs_sub _ _
      _ ≤ C + C := add_le_add (hC a) (hC b)
      _ = 2 * C := by ring
  have ht1 : 0 ≤ (2 * C / R) * a := by positivity
  have ht2 : 0 ≤ (2 * C / η) * (a - b) := by positivity
  by_cases haR : R < a
  · have h1 : 2 * C ≤ (2 * C / R) * a := by
      have : (2 * C / R) * R = 2 * C := div_mul_cancel₀ _ hR0.ne'
      have hmul : (2 * C / R) * R ≤ (2 * C / R) * a :=
        mul_le_mul_of_nonneg_left (le_of_lt haR) (by positivity)
      linarith
    linarith
  · push Not at haR
    by_cases hgap : η ≤ a - b
    · have h2 : 2 * C ≤ (2 * C / η) * (a - b) := by
        have : (2 * C / η) * η = 2 * C := div_mul_cancel₀ _ hη0.ne'
        have hmul : (2 * C / η) * η ≤ (2 * C / η) * (a - b) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
        linarith
      linarith
    · push Not at hgap
      have hclose : |g a - g b| < ε / 12 := by
        refine huc a ⟨ha0, by linarith⟩ b ⟨hb0, by linarith⟩ ?_
        rw [abs_of_nonneg hdiff0]
        exact hgap
      linarith

end Helpers

end OMA.Mo500661Proof

theorem OMA.solution : type_of% @OMA.S_mo_500661.main := by
  open OMA.Mo500661Proof in
  intro H _ _ _ _ hH _ _ ι _ _ _ μs _ μ _ h1 hint hintμ h2 g
  obtain ⟨w, b, hb_coe⟩ := exists_hilbertBasis ℝ H
  have : Countable w := countable_of_orthonormal (by rw [← hb_coe]; exact b.orthonormal)
  have : Nonempty w := nonempty_of_not_finiteDimensional hH b
  obtain ⟨e, he⟩ := exists_surjective_nat w
  let ψ : ℕ → BoundedContinuousFunction (WeakSpace ℝ H) ℝ :=
    fun n => approxNorm b ((Finset.range n).image e) (n : ℝ)
  have hψ_cont : ∀ n, Continuous (fun x : H => ψ n (toWeakSpace ℝ H x)) := fun n =>
    (ψ n).continuous.comp (toWeakSpaceCLM ℝ H).continuous
  have hψ_int : ∀ (n : ℕ) (ν : Measure H) [IsProbabilityMeasure ν],
      Integrable (fun x : H => ψ n (toWeakSpace ℝ H x)) ν := by
    intro n ν _
    exact Integrable.of_bound (hψ_cont n).aestronglyMeasurable ‖ψ n‖
      (Eventually.of_forall fun x => (ψ n).norm_coe_le_norm _)
  have hg_norm_int : ∀ (ν : Measure H) [IsProbabilityMeasure ν],
      Integrable (fun x : H => g ‖x‖) ν := by
    intro ν _
    exact Integrable.of_bound (g.continuous.comp continuous_norm).aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun x => g.norm_coe_le_norm _)
  have hgψ_int : ∀ (n : ℕ) (ν : Measure H) [IsProbabilityMeasure ν],
      Integrable (fun x : H => g (ψ n (toWeakSpace ℝ H x))) ν := by
    intro n ν _
    exact Integrable.of_bound (g.continuous.comp (hψ_cont n)).aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun x => g.norm_coe_le_norm _)
  have hdct : Tendsto (fun n : ℕ => ∫ x, ψ n (toWeakSpace ℝ H x) ∂μ) atTop
      (𝓝 (∫ x, ‖x‖ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖x‖)
      (fun n => (hψ_cont n).aestronglyMeasurable) hintμ
      (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => by convert tendsto_approxNorm b e he x)
    rw [Real.norm_eq_abs, abs_of_nonneg (approxNorm_nonneg b _ (Nat.cast_nonneg n) x)]
    exact approxNorm_le_norm b _ _ x
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := ‖g‖ + 1
  have hC0 : 0 < C := by positivity
  have hC_bd : ∀ t, |g t| ≤ C := fun t => by
    have := g.norm_coe_le_norm t
    rw [Real.norm_eq_abs] at this
    dsimp [C]; linarith
  let Iμ : ℝ := ∫ x, ‖x‖ ∂μ
  have hIμ0 : 0 ≤ Iμ := integral_nonneg fun x => norm_nonneg x
  let R : ℝ := 12 * C * (Iμ + 1) / ε + 1
  have hR0 : 0 < R := by positivity
  have hR_bound : (2 * C / R) * (Iμ + 1) < ε / 6 := by
    have h1 : 12 * C * (Iμ + 1) / ε < R := by dsimp [R]; linarith
    have h2 : 12 * C * (Iμ + 1) < R * ε := (div_lt_iff₀ hε).mp h1
    rw [mul_comm (2 * C / R), ← mul_div_assoc, div_lt_iff₀ hR0]
    linarith
  have huc_on : UniformContinuousOn g (Set.Icc (0 : ℝ) (R + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_on
  obtain ⟨η, hη0, huc⟩ := huc_on (ε / 12) (by linarith)
  have huc' : ∀ u ∈ Set.Icc (0 : ℝ) (R + 1), ∀ v ∈ Set.Icc (0 : ℝ) (R + 1),
      |u - v| < η → |g u - g v| < ε / 12 := by
    intro u hu v hv huv
    simpa [Real.dist_eq] using huc u hu v hv (by simpa [Real.dist_eq] using huv)
  have hdiff_tend : Tendsto (fun n : ℕ => ∫ x, (‖x‖ - ψ n (toWeakSpace ℝ H x)) ∂μ)
      atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := ∫ x, ‖x‖ ∂μ)).sub hdct
    rw [sub_self] at hsub
    refine hsub.congr fun n => ?_
    exact (integral_sub hintμ (hψ_int n μ)).symm
  have hηε : 0 < η * ε / (24 * C) := by positivity
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hdiff_tend (η * ε / (24 * C)) hηε)
  have hn_diff : ∫ x, (‖x‖ - ψ n (toWeakSpace ℝ H x)) ∂μ < η * ε / (24 * C) := by
    have h := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_lt] at h
    exact h.2
  have hbound_nu : ∀ (ν : Measure H) [IsProbabilityMeasure ν]
      (hν_int : Integrable (fun x : H => ‖x‖) ν),
      |∫ x, g ‖x‖ ∂ν - ∫ x, g (ψ n (toWeakSpace ℝ H x)) ∂ν| ≤
        ε / 12 + (2 * C / R) * (∫ x, ‖x‖ ∂ν) +
        (2 * C / η) * (∫ x, (‖x‖ - ψ n (toWeakSpace ℝ H x)) ∂ν) := by
    intro ν _ hν_int
    rw [← integral_sub (hg_norm_int ν) (hgψ_int n ν)]
    have hpt : ∀ x : H,
        |g ‖x‖ - g (ψ n (toWeakSpace ℝ H x))| ≤
          ε / 12 + (2 * C / R) * ‖x‖ + (2 * C / η) * (‖x‖ - ψ n (toWeakSpace ℝ H x)) :=
      fun x => pointwise_g_diff_bound g hC_bd hC0 hR0 hη0 hε huc'
        (approxNorm_nonneg b _ (Nat.cast_nonneg n) x) (approxNorm_le_norm b _ _ x)
    have hrhs_int : Integrable (fun x : H =>
        ε / 12 + (2 * C / R) * ‖x‖ + (2 * C / η) * (‖x‖ - ψ n (toWeakSpace ℝ H x))) ν :=
      ((integrable_const (ε / 12)).add (hν_int.const_mul (2 * C / R))).add
        ((hν_int.sub (hψ_int n ν)).const_mul (2 * C / η))
    calc |∫ x, (g ‖x‖ - g (ψ n (toWeakSpace ℝ H x))) ∂ν|
        ≤ ∫ x, |g ‖x‖ - g (ψ n (toWeakSpace ℝ H x))| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (ε / 12 + (2 * C / R) * ‖x‖ +
            (2 * C / η) * (‖x‖ - ψ n (toWeakSpace ℝ H x))) ∂ν :=
          integral_mono ((hg_norm_int ν).sub (hgψ_int n ν)).abs hrhs_int hpt
      _ = ε / 12 + (2 * C / R) * (∫ x, ‖x‖ ∂ν) +
            (2 * C / η) * (∫ x, (‖x‖ - ψ n (toWeakSpace ℝ H x)) ∂ν) := by
          have hint1 : Integrable (fun x : H => ε / 12 + (2 * C / R) * ‖x‖) ν :=
            (integrable_const _).add (hν_int.const_mul _)
          have hint2 : Integrable (fun x : H => (2 * C / η) * (‖x‖ - ψ n (toWeakSpace ℝ H x))) ν :=
            (hν_int.sub (hψ_int n ν)).const_mul _
          rw [integral_add hint1 hint2,
              integral_add (integrable_const _) (hν_int.const_mul _),
              integral_const, smul_eq_mul, integral_const_mul, integral_const_mul]
          simp [Measure.real]
  have hμ_err : |∫ x, g ‖x‖ ∂μ - ∫ x, g (ψ n (toWeakSpace ℝ H x)) ∂μ| < ε / 3 := by
    have h1 := hbound_nu μ hintμ
    have h2' : (2 * C / R) * Iμ < ε / 6 := by
      have : (2 * C / R) * Iμ ≤ (2 * C / R) * (Iμ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h3' : (2 * C / η) * (∫ x, (‖x‖ - ψ n (toWeakSpace ℝ H x)) ∂μ) < ε / 12 := by
      have : (2 * C / η) * (η * ε / (24 * C)) = ε / 12 := by
        field_simp; ring
      have hmul := mul_lt_mul_of_pos_left hn_diff (by positivity : 0 < 2 * C / η)
      linarith
    linarith
  let gψ : BoundedContinuousFunction (WeakSpace ℝ H) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => g (ψ n x), g.continuous.comp (ψ n).continuous⟩
      (2 * C)
      (fun x y => by
        rw [Real.dist_eq]
        calc |g (ψ n x) - g (ψ n y)| ≤ |g (ψ n x)| + |g (ψ n y)| := abs_sub _ _
          _ ≤ C + C := add_le_add (hC_bd _) (hC_bd _)
          _ = 2 * C := by ring)
  have hev1 : ∀ᶠ a in atTop, ∫ x, ‖x‖ ∂(μs a) < Iμ + 1 :=
    (tendsto_order.mp h2).2 (Iμ + 1) (by linarith)
  have hdiff_a : Tendsto (fun a => ∫ x, (‖x‖ - ψ n (toWeakSpace ℝ H x)) ∂(μs a))
      atTop (𝓝 (∫ x, (‖x‖ - ψ n (toWeakSpace ℝ H x)) ∂μ)) := by
    have hsub := h2.sub (h1 (ψ n))
    rw [← integral_sub hintμ (hψ_int n μ)] at hsub
    exact hsub.congr fun a => (integral_sub (hint a) (hψ_int n (μs a))).symm
  have hev2 : ∀ᶠ a in atTop,
      ∫ x, (‖x‖ - ψ n (toWeakSpace ℝ H x)) ∂(μs a) < η * ε / (24 * C) :=
    (tendsto_order.mp hdiff_a).2 _ hn_diff
  have hev3 : ∀ᶠ a in atTop,
      |∫ x, g (ψ n (toWeakSpace ℝ H x)) ∂(μs a) - ∫ x, g (ψ n (toWeakSpace ℝ H x)) ∂μ| < ε / 3 := by
    have hg1 := Metric.tendsto_nhds.mp (h1 gψ) (ε / 3) (by linarith)
    filter_upwards [hg1] with a ha
    simpa [gψ, Real.dist_eq] using ha
  filter_upwards [hev1, hev2, hev3] with a h_norm_a h_diff_a h_mid_a
  have hμa_err : |∫ x, g ‖x‖ ∂(μs a) - ∫ x, g (ψ n (toWeakSpace ℝ H x)) ∂(μs a)| < ε / 3 := by
    have h1' := hbound_nu (μs a) (hint a)
    have h2' : (2 * C / R) * (∫ x, ‖x‖ ∂(μs a)) < ε / 6 := by
      have hmul := mul_lt_mul_of_pos_left h_norm_a (by positivity : 0 < 2 * C / R)
      linarith
    have h3' : (2 * C / η) * (∫ x, (‖x‖ - ψ n (toWeakSpace ℝ H x)) ∂(μs a)) < ε / 12 := by
      have : (2 * C / η) * (η * ε / (24 * C)) = ε / 12 := by
        field_simp; ring
      have hmul := mul_lt_mul_of_pos_left h_diff_a (by positivity : 0 < 2 * C / η)
      linarith
    linarith
  rw [Real.dist_eq]
  have htri1 := abs_sub_le (∫ x, g ‖x‖ ∂(μs a)) (∫ x, g (ψ n (toWeakSpace ℝ H x)) ∂(μs a)) (∫ x, g ‖x‖ ∂μ)
  have htri2 := abs_sub_le (∫ x, g (ψ n (toWeakSpace ℝ H x)) ∂(μs a)) (∫ x, g (ψ n (toWeakSpace ℝ H x)) ∂μ) (∫ x, g ‖x‖ ∂μ)
  rw [abs_sub_comm (∫ x, g (ψ n (toWeakSpace ℝ H x)) ∂μ) (∫ x, g ‖x‖ ∂μ)] at htri2
  linarith
