import OMAStatements.S_mo_309564
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma

namespace Mo309564

open MeasureTheory Filter Topology

/-- Every compact topological space charted over `EuclideanSpace ℝ (Fin d)` is second-countable,
being covered by finitely many open chart sources each homeomorphic to an open subset of `ℝ^d`. -/
private theorem secondCountable_of_compact_charted (d : ℕ) (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin d)) K] :
    SecondCountableTopology K := by
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : K => (chartAt (EuclideanSpace ℝ (Fin d)) x).source)
    (fun x => (chartAt (EuclideanSpace ℝ (Fin d)) x).open_source)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_chart_source (EuclideanSpace ℝ (Fin d)) x⟩)
  have hsc : ∀ x : K, SecondCountableTopology (chartAt (EuclideanSpace ℝ (Fin d)) x).source :=
    fun x => (chartAt (EuclideanSpace ℝ (Fin d)) x).toHomeomorphSourceTarget.secondCountableTopology
  choose B hBc hBbasis using fun x : F =>
    @TopologicalSpace.exists_countable_basis _ _ (hsc x.1)
  let S : Set (Set K) := ⋃ x : F, (fun V : Set (chartAt (EuclideanSpace ℝ (Fin d)) x.1).source =>
    (Subtype.val : (chartAt (EuclideanSpace ℝ (Fin d)) x.1).source → K) '' V) '' B x
  have hSc : S.Countable := Set.countable_iUnion fun x => (hBc x).image _
  have hSopen : ∀ U ∈ S, IsOpen U := by
    rintro U ⟨_, ⟨x, rfl⟩, V, hVB, rfl⟩
    exact (chartAt (EuclideanSpace ℝ (Fin d)) x.1).open_source.isOpenMap_subtype_val V
      ((hBbasis x).2.isOpen hVB)
  refine ⟨⟨S, hSc, (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds hSopen fun a U ha hU => ?_).eq_generateFrom⟩⟩
  obtain ⟨x, hxF, hax⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ a))
  let x' : F := ⟨x, hxF⟩
  have hpre : IsOpen ((Subtype.val : (chartAt (EuclideanSpace ℝ (Fin d)) x).source → K) ⁻¹' U) :=
    hU.preimage continuous_subtype_val
  obtain ⟨V, hVB, haV, hVU⟩ := (hBbasis x').2.exists_subset_of_mem_open (a := ⟨a, hax⟩) ha hpre
  exact ⟨Subtype.val '' V, Set.mem_iUnion.mpr ⟨x', ⟨V, hVB, rfl⟩⟩, ⟨⟨a, hax⟩, haV, rfl⟩,
    by rintro _ ⟨y, hy, rfl⟩; exact hVU hy⟩

/-- Autocorrelation `(φ ⋆ φ̃)(g) = ∫ y, φ(g y) * conj(φ y) dμ(y)` of `φ ∈ C(K, ℂ)`. -/
private noncomputable def autoCorr {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (φ : C(K, ℂ)) (g : K) : ℂ :=
  ∫ y : K, φ (g * y) * star (φ y) ∂μ

private theorem autoCorr_continuous_and_bound {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] (φ : C(K, ℂ)) (hφ : ‖φ‖ ≤ 1) :
    Continuous (autoCorr μ φ) ∧ ∀ g : K, ‖autoCorr μ φ g‖ ≤ μ.real Set.univ := by
  have hpt : ∀ x : K, ‖φ x‖ ≤ 1 := fun x => (ContinuousMap.norm_coe_le_norm φ x).trans hφ
  have hprod : ∀ g y : K, ‖φ (g * y) * star (φ y)‖ ≤ 1 := fun g y => by
    rw [norm_mul, norm_star]; exact mul_le_one₀ (hpt _) (norm_nonneg _) (hpt _)
  refine ⟨?_, fun g => ?_⟩
  · have hcont : Continuous (fun p : K × K => φ (p.1 * p.2) * star (φ p.2)) :=
      (φ.continuous.comp (continuous_fst.mul continuous_snd)).mul
        (continuous_star.comp (φ.continuous.comp continuous_snd))
    exact continuous_iff_continuousAt.mpr fun g₀ =>
      continuousAt_of_dominated
        (bound := fun _ : K => (1 : ℝ))
        (Eventually.of_forall fun g =>
          (hcont.comp (Continuous.prodMk_right g)).aestronglyMeasurable)
        (Eventually.of_forall fun g => Eventually.of_forall fun y => hprod g y)
        (integrable_const (1 : ℝ))
        (Eventually.of_forall fun y =>
          (hcont.comp (Continuous.prodMk_left y)).continuousAt)
  · refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ y : K, ‖φ (g * y) * star (φ y)‖ ∂μ
        ≤ ∫ _ : K, (1 : ℝ) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const 1) (Eventually.of_forall fun y => hprod g y)
      _ = μ.real Set.univ := by simp

private theorem autoCorr_inv {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure]
    (φ : C(K, ℂ)) (g : K) :
    autoCorr μ φ g⁻¹ = star (autoCorr μ φ g) := by
  unfold autoCorr
  have h1 : (∫ y : K, φ (g⁻¹ * y) * star (φ (g * (g⁻¹ * y))) ∂μ) =
      ∫ y : K, φ y * star (φ (g * y)) ∂μ :=
    (measurePreserving_mul_left μ g⁻¹).integral_comp
      (Homeomorph.mulLeft g⁻¹).measurableEmbedding (fun y : K => φ y * star (φ (g * y)))
  simp only [mul_inv_cancel_left] at h1
  rw [h1, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [mul_comm]

private theorem autoCorr_gram {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure]
    (φ : C(K, ℂ)) (s : Finset K) (c : K → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * autoCorr μ φ (j⁻¹ * i)) =
      ((∫ z : K, ‖∑ j ∈ s, c j * φ (j⁻¹ * z)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hshift : ∀ i j : K, autoCorr μ φ (j⁻¹ * i) =
      ∫ z : K, φ (j⁻¹ * z) * star (φ (i⁻¹ * z)) ∂μ := fun i j => by
    unfold autoCorr
    have h : (∫ y : K, φ (j⁻¹ * (i * y)) * star (φ (i⁻¹ * (i * y))) ∂μ) =
        ∫ z : K, φ (j⁻¹ * z) * star (φ (i⁻¹ * z)) ∂μ :=
      (measurePreserving_mul_left μ i).integral_comp (Homeomorph.mulLeft i).measurableEmbedding
        (fun z : K => φ (j⁻¹ * z) * star (φ (i⁻¹ * z)))
    simpa only [inv_mul_cancel_left, mul_assoc] using h
  have hint : ∀ i j : K,
      Integrable (fun z : K => star (c i) * c j * (φ (j⁻¹ * z) * star (φ (i⁻¹ * z)))) μ :=
    fun i j => (continuous_const.mul ((φ.continuous.comp (continuous_const.mul continuous_id)).mul
      (continuous_star.comp
        (φ.continuous.comp (continuous_const.mul continuous_id))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hshift, ← integral_const_mul]
  simp_rw [← integral_finsetSum s fun j _ => hint _ j]
  rw [← integral_finsetSum s fun i _ => integrable_finsetSum s fun j _ => hint i j]
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans integral_ofReal
  have hsq : (((‖∑ j ∈ s, c j * φ (j⁻¹ * z)‖ ^ 2 : ℝ) : ℂ)) =
      star (∑ i ∈ s, c i * φ (i⁻¹ * z)) * ∑ j ∈ s, c j * φ (j⁻¹ * z) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine Eq.trans ?_ hsq.symm
  rw [star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  simp only [star_mul']; ring

private theorem autoCorr_L2_form {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsHaarMeasure]
    (φ : C(K, ℂ)) (hφ : ‖φ‖ ≤ 1) (w : K → ℂ) (hw : Integrable w μ) :
    (∫ k : K, star (w k) * (∫ x : K, autoCorr μ φ (x⁻¹ * k) * w x ∂μ) ∂μ) =
      ((∫ z : K, ‖∫ x : K, w x * φ (x⁻¹ * z) ∂μ‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hpt : ∀ a : K, ‖φ a‖ ≤ 1 := fun a => (ContinuousMap.norm_coe_le_norm φ a).trans hφ
  have hshift : ∀ x k : K, autoCorr μ φ (x⁻¹ * k) =
      ∫ z : K, φ (x⁻¹ * z) * star (φ (k⁻¹ * z)) ∂μ := fun x k => by
    unfold autoCorr
    have h : (∫ y : K, φ (x⁻¹ * (k * y)) * star (φ (k⁻¹ * (k * y))) ∂μ) =
        ∫ z : K, φ (x⁻¹ * z) * star (φ (k⁻¹ * z)) ∂μ :=
      (measurePreserving_mul_left μ k).integral_comp (Homeomorph.mulLeft k).measurableEmbedding
        (fun z : K => φ (x⁻¹ * z) * star (φ (k⁻¹ * z)))
    simpa only [inv_mul_cancel_left, mul_assoc] using h
  let F : K → K → K → ℂ := fun k x z =>
    star (w k) * w x * (φ (x⁻¹ * z) * star (φ (k⁻¹ * z)))
  have hFm : AEStronglyMeasurable (fun p : (K × K) × K => F p.1.1 p.1.2 p.2)
      ((μ.prod μ).prod μ) := by
    have hwk : AEStronglyMeasurable (fun p : (K × K) × K => star (w p.1.1))
        ((μ.prod μ).prod μ) :=
      hw.aestronglyMeasurable.star.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst)
    have hwx : AEStronglyMeasurable (fun p : (K × K) × K => w p.1.2)
        ((μ.prod μ).prod μ) :=
      hw.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst)
    have hcφ : Continuous (fun p : (K × K) × K =>
        φ (p.1.2⁻¹ * p.2) * star (φ (p.1.1⁻¹ * p.2))) :=
      (φ.continuous.comp ((continuous_snd.comp continuous_fst).inv.mul continuous_snd)).mul
        (continuous_star.comp
          (φ.continuous.comp ((continuous_fst.comp continuous_fst).inv.mul continuous_snd)))
    exact (hwk.mul hwx).mul hcφ.aestronglyMeasurable
  have hFi : Integrable (fun p : (K × K) × K => F p.1.1 p.1.2 p.2) ((μ.prod μ).prod μ) := by
    have hdom : Integrable (fun p : (K × K) × K => (‖w p.1.1‖ * ‖w p.1.2‖) * (1 : ℝ))
        ((μ.prod μ).prod μ) :=
      (hw.norm.mul_prod hw.norm).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hFm (Eventually.of_forall fun p => ?_)
    dsimp only [F]; rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, mul_one]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_one₀ (hpt _) (norm_nonneg _) (hpt _))
  have hlhs : (∫ k : K, star (w k) * (∫ x : K, autoCorr μ φ (x⁻¹ * k) * w x ∂μ) ∂μ) =
      ∫ p : K × K, ∫ z : K, F p.1 p.2 z ∂μ ∂(μ.prod μ) := by
    have heq : ∀ k : K, star (w k) * (∫ x : K, autoCorr μ φ (x⁻¹ * k) * w x ∂μ) =
        ∫ x : K, ∫ z : K, F k x z ∂μ ∂μ := fun k => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [hshift x k, ← integral_mul_const, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only [F]; ring)
    simp_rw [heq]
    have hpz : Integrable (fun p : K × K => ∫ z : K, F p.1 p.2 z ∂μ) (μ.prod μ) :=
      hFi.integral_prod_left
    exact (integral_prod _ hpz).symm
  rw [hlhs, integral_integral_swap hFi]
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans integral_ofReal
  have hprod_z : (∫ p : K × K, F p.1 p.2 z ∂(μ.prod μ)) =
      (∫ k : K, star (w k * φ (k⁻¹ * z)) ∂μ) * ∫ x : K, w x * φ (x⁻¹ * z) ∂μ := by
    have heq : (fun p : K × K => F p.1 p.2 z) =
        fun p : K × K => star (w p.1 * φ (p.1⁻¹ * z)) * (w p.2 * φ (p.2⁻¹ * z)) := by
      ext p; simp only [F, star_mul']; ring
    rw [heq]; exact integral_prod_mul (fun k => star (w k * φ (k⁻¹ * z)))
      (fun x => w x * φ (x⁻¹ * z))
  rw [hprod_z]; simp_rw [Complex.star_def]
  rw [integral_conj, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast

/-- For every compact second-countable Hausdorff topological group `K` with left Haar measure `μ`,
`L^2(K, μ)` possesses a cyclic vector for the left regular representation whose translates
`{k · v : k ∈ K}` are linearly independent over `ℂ`. -/
private theorem exists_cyclic_linearIndependent (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure] :
    ∃ v : Lp ℂ 2 μ,
      OMA.S_mo_309564.IsCyclicVector μ v ∧
      LinearIndependent ℂ (fun k : K => OMA.S_mo_309564.leftRegular μ k v) := by
  let B : Set C(K, ℂ) := Metric.closedBall 0 1
  have hBne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have : Nonempty B := hBne.to_subtype
  obtain ⟨φB, hφB⟩ := TopologicalSpace.exists_dense_seq B
  let φ : ℕ → C(K, ℂ) := fun n => (φB n).1
  have hφ_le : ∀ n : ℕ, ‖φ n‖ ≤ 1 := fun n => mem_closedBall_zero_iff.mp (φB n).2
  have hφ_approx : ∀ f : C(K, ℂ), ‖f‖ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ‖φ n - f‖ < ε :=
    fun f hf ε hε => by
      have hfB : f ∈ B := mem_closedBall_zero_iff.mpr hf
      obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hφB ⟨f, hfB⟩ ε hε
      exact ⟨n, by rwa [Subtype.dist_eq, dist_comm, dist_eq_norm] at hn⟩
  set M : ℝ := μ.real Set.univ
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  let wt : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hwt_pos : ∀ n : ℕ, 0 < wt n := fun _ => by positivity
  have hwt_sum : Summable wt := summable_geometric_two
  have hsum_bd : Summable (fun n : ℕ => wt n * M) := hwt_sum.mul_right M
  have hac : ∀ n : ℕ, Continuous (autoCorr μ (φ n)) ∧ ∀ g : K, ‖autoCorr μ (φ n) g‖ ≤ M :=
    fun n => autoCorr_continuous_and_bound μ (φ n) (hφ_le n)
  have hterm_le : ∀ (n : ℕ) (g : K), ‖((wt n : ℝ) : ℂ) * autoCorr μ (φ n) g‖ ≤ wt n * M :=
    fun n g => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwt_pos n).le]
      exact mul_le_mul_of_nonneg_left ((hac n).2 g) (hwt_pos n).le
  have hterm_sum : ∀ g : K, Summable (fun n : ℕ => ((wt n : ℝ) : ℂ) * autoCorr μ (φ n) g) :=
    fun g => Summable.of_norm_bounded hsum_bd fun n => hterm_le n g
  let v₀ : C(K, ℂ) :=
    ⟨fun g => ∑' n : ℕ, ((wt n : ℝ) : ℂ) * autoCorr μ (φ n) g,
      continuous_tsum (fun n => continuous_const.mul (hac n).1) hsum_bd hterm_le⟩
  let v : Lp ℂ 2 μ := v₀.toLp 2 μ ℂ
  have hlr_ae : ∀ k : K, (OMA.S_mo_309564.leftRegular μ k v : K → ℂ) =ᵐ[μ]
      fun x => v₀ (k⁻¹ * x) := fun k => by
    unfold OMA.S_mo_309564.leftRegular
    exact (Lp.coeFn_compMeasurePreserving v (measurePreserving_mul_left μ k⁻¹)).trans
      ((measurePreserving_mul_left μ k⁻¹).quasiMeasurePreserving.ae_eq
        (ContinuousMap.coeFn_toAEEqFun μ v₀))
  refine ⟨v, ?_, ?_⟩
  · -- Part 1: Cyclicity of v in L^2(K, μ)
    let S : Submodule ℂ (Lp ℂ 2 μ) :=
      Submodule.span ℂ (Set.range fun k : K => OMA.S_mo_309564.leftRegular μ k v)
    change Dense (S : Set (Lp ℂ 2 μ))
    suffices htop : S.topologicalClosure = ⊤ from
      dense_iff_closure_eq.mpr (by rw [← S.topologicalClosure_coe, htop]; rfl)
    rw [Submodule.eq_top_iff']
    intro u
    have horth_zero : ∀ w ∈ S.topologicalClosureᗮ, w = 0 := by
      intro w hw
      have hkw : ∀ k : K, @inner ℂ _ _ (OMA.S_mo_309564.leftRegular μ k v) w = 0 := fun k =>
        inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ _).mp hw _
          (S.le_topologicalClosure (Submodule.subset_span ⟨k, rfl⟩)))
      have hw1 : Integrable (w : K → ℂ) μ := (Lp.memLp w).integrable one_le_two
      have hv_inv : ∀ g : K, star (v₀ g) = v₀ g⁻¹ := fun g => by
        change star (∑' n : ℕ, ((wt n : ℝ) : ℂ) * autoCorr μ (φ n) g) =
          ∑' n : ℕ, ((wt n : ℝ) : ℂ) * autoCorr μ (φ n) g⁻¹
        rw [Complex.star_def, Complex.conj_tsum]
        exact tsum_congr fun n => by
          rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, autoCorr_inv]
      have hzero_k : ∀ k : K, (∫ x : K, v₀ (x⁻¹ * k) * (w : K → ℂ) x ∂μ) = 0 := fun k => by
        rw [← hkw k, L2.inner_def]
        refine integral_congr_ae ((hlr_ae k).mono fun x hx => ?_)
        dsimp only at hx ⊢
        rw [RCLike.inner_apply, hx, ← Complex.star_def, hv_inv, mul_inv_rev, inv_inv, mul_comm]
      have htot : (∑' n : ℕ, ((wt n : ℝ) : ℂ) *
          ((∫ z : K, ‖∫ x : K, (w : K → ℂ) x * φ n (x⁻¹ * z) ∂μ‖ ^ 2 ∂μ : ℝ) : ℂ)) = 0 := by
        have h1 : ∀ n : ℕ, ((∫ z : K,
            ‖∫ x : K, (w : K → ℂ) x * φ n (x⁻¹ * z) ∂μ‖ ^ 2 ∂μ : ℝ) : ℂ) =
            ∫ k : K, star ((w : K → ℂ) k) *
              (∫ x : K, autoCorr μ (φ n) (x⁻¹ * k) * (w : K → ℂ) x ∂μ) ∂μ :=
          fun n => (autoCorr_L2_form μ (φ n) (hφ_le n) w hw1).symm
        simp_rw [h1]
        have hsum_k : ∀ k : K, star ((w : K → ℂ) k) *
            (∫ x : K, v₀ (x⁻¹ * k) * (w : K → ℂ) x ∂μ) =
            ∑' n : ℕ, ((wt n : ℝ) : ℂ) * (star ((w : K → ℂ) k) *
              ∫ x : K, autoCorr μ (φ n) (x⁻¹ * k) * (w : K → ℂ) x ∂μ) := fun k => by
          have hin : (∫ x : K, v₀ (x⁻¹ * k) * (w : K → ℂ) x ∂μ) =
              ∑' n : ℕ, ∫ x : K,
                (((wt n : ℝ) : ℂ) * autoCorr μ (φ n) (x⁻¹ * k)) * (w : K → ℂ) x ∂μ := by
            simp_rw [show ∀ x : K, v₀ (x⁻¹ * k) * (w : K → ℂ) x =
              ∑' n : ℕ, (((wt n : ℝ) : ℂ) * autoCorr μ (φ n) (x⁻¹ * k)) * (w : K → ℂ) x from
              fun x => tsum_mul_right.symm]
            refine integral_tsum
              (fun n => ((continuous_const.mul ((hac n).1.comp
                (continuous_inv.mul continuous_const))).aestronglyMeasurable).mul
                hw1.aestronglyMeasurable) ?_
            have hne_top : (∫⁻ x : K, ‖(w : K → ℂ) x‖ₑ ∂μ) ≠ ⊤ := hw1.2.ne
            refine ne_top_of_le_ne_top
              (ENNReal.mul_ne_top (@ENNReal.ofReal_ne_top (∑' n : ℕ, wt n * M)) hne_top) ?_
            calc (∑' n : ℕ, ∫⁻ x : K,
                  ‖(((wt n : ℝ) : ℂ) * autoCorr μ (φ n) (x⁻¹ * k)) * (w : K → ℂ) x‖ₑ ∂μ)
                ≤ ∑' n : ℕ, ENNReal.ofReal (wt n * M) * ∫⁻ x : K, ‖(w : K → ℂ) x‖ₑ ∂μ :=
                  ENNReal.tsum_le_tsum fun n => by
                    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                    refine lintegral_mono fun x => ?_
                    rw [← ofReal_norm, ← ofReal_norm,
                      ← ENNReal.ofReal_mul (mul_nonneg (hwt_pos n).le hM0)]
                    exact ENNReal.ofReal_le_ofReal (by
                      rw [norm_mul]
                      exact mul_le_mul_of_nonneg_right (hterm_le n _) (norm_nonneg _))
              _ = ENNReal.ofReal (∑' n : ℕ, wt n * M) * ∫⁻ x : K, ‖(w : K → ℂ) x‖ₑ ∂μ := by
                  rw [ENNReal.tsum_mul_right,
                    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hwt_pos n).le hM0) hsum_bd]
          rw [hin, ← tsum_mul_left]
          refine tsum_congr fun n => ?_
          simp_rw [mul_assoc]; rw [integral_const_mul]; ring
        have hIc : ∀ n : ℕ, Continuous (fun k : K =>
            ∫ x : K, autoCorr μ (φ n) (x⁻¹ * k) * (w : K → ℂ) x ∂μ) :=
          fun n => continuous_iff_continuousAt.mpr fun _ =>
            continuousAt_of_dominated (bound := fun x => M * ‖(w : K → ℂ) x‖)
              (Eventually.of_forall fun k =>
                (((hac n).1.comp (continuous_inv.mul continuous_const)).aestronglyMeasurable).mul
                  hw1.aestronglyMeasurable)
              (Eventually.of_forall fun k => Eventually.of_forall fun x => by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hac n).2 _) (norm_nonneg _))
              (hw1.norm.const_mul M)
              (Eventually.of_forall fun x =>
                (((hac n).1.comp
                  (continuous_const.mul continuous_id)).mul continuous_const).continuousAt)
        have hint_n : (∫ k : K, ∑' n : ℕ, ((wt n : ℝ) : ℂ) * (star ((w : K → ℂ) k) *
            ∫ x : K, autoCorr μ (φ n) (x⁻¹ * k) * (w : K → ℂ) x ∂μ) ∂μ) =
            ∑' n : ℕ, ∫ k : K, ((wt n : ℝ) : ℂ) * (star ((w : K → ℂ) k) *
              ∫ x : K, autoCorr μ (φ n) (x⁻¹ * k) * (w : K → ℂ) x ∂μ) ∂μ := by
          refine integral_tsum (fun n => continuous_const.aestronglyMeasurable.mul
            (hw1.aestronglyMeasurable.star.mul (hIc n).aestronglyMeasurable)) ?_
          set Iw : ℝ := ∫ x : K, ‖(w : K → ℂ) x‖ ∂μ
          have hIw0 : 0 ≤ Iw := integral_nonneg fun _ => norm_nonneg _
          have hne_top : (∫⁻ k : K, ‖(w : K → ℂ) k‖ₑ ∂μ) ≠ ⊤ := hw1.2.ne
          refine ne_top_of_le_ne_top
            (ENNReal.mul_ne_top (@ENNReal.ofReal_ne_top (∑' n : ℕ, wt n * M * Iw)) hne_top) ?_
          have hib : ∀ (n : ℕ) (k : K),
              ‖∫ x : K, autoCorr μ (φ n) (x⁻¹ * k) * (w : K → ℂ) x ∂μ‖ ≤ M * Iw :=
            fun n k => (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
              (Eventually.of_forall fun _ => norm_nonneg _) (hw1.norm.const_mul M)
              (Eventually.of_forall fun x => by
                dsimp only; rw [norm_mul]
                exact mul_le_mul_of_nonneg_right ((hac n).2 _) (norm_nonneg _))).trans_eq
              (integral_const_mul M _))
          have hbd : ∀ (n : ℕ) (k : K), ‖((wt n : ℝ) : ℂ) * (star ((w : K → ℂ) k) *
              ∫ x : K, autoCorr μ (φ n) (x⁻¹ * k) * (w : K → ℂ) x ∂μ)‖ ≤
              (wt n * M * Iw) * ‖(w : K → ℂ) k‖ := fun n k => by
            rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
              Real.norm_of_nonneg (hwt_pos n).le]
            exact (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hib n k) (norm_nonneg ((w : K → ℂ) k)))
              (hwt_pos n).le).trans_eq (by ring)
          calc (∑' n : ℕ, ∫⁻ k : K, ‖((wt n : ℝ) : ℂ) * (star ((w : K → ℂ) k) *
                ∫ x : K, autoCorr μ (φ n) (x⁻¹ * k) * (w : K → ℂ) x ∂μ)‖ₑ ∂μ)
              ≤ ∑' n : ℕ, ENNReal.ofReal (wt n * M * Iw) * ∫⁻ k : K, ‖(w : K → ℂ) k‖ₑ ∂μ :=
                ENNReal.tsum_le_tsum fun n => by
                  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  refine lintegral_mono fun k => ?_
                  rw [← ofReal_norm, ← ofReal_norm,
                    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hwt_pos n).le hM0) hIw0)]
                  exact ENNReal.ofReal_le_ofReal (hbd n k)
            _ = ENNReal.ofReal (∑' n : ℕ, wt n * M * Iw) * ∫⁻ k : K, ‖(w : K → ℂ) k‖ₑ ∂μ := by
                rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
                  (fun n => mul_nonneg (mul_nonneg (hwt_pos n).le hM0) hIw0)
                  (hsum_bd.mul_right Iw)]
        rw [show (∑' n : ℕ, ((wt n : ℝ) : ℂ) * ∫ k : K, star ((w : K → ℂ) k) *
              (∫ x : K, autoCorr μ (φ n) (x⁻¹ * k) * (w : K → ℂ) x ∂μ) ∂μ) =
            ∑' n : ℕ, ∫ k : K, ((wt n : ℝ) : ℂ) * (star ((w : K → ℂ) k) *
              ∫ x : K, autoCorr μ (φ n) (x⁻¹ * k) * (w : K → ℂ) x ∂μ) ∂μ from
          tsum_congr fun n => (integral_const_mul _ _).symm,
          ← hint_n, ← integral_congr_ae (Eventually.of_forall hsum_k)]
        simp [hzero_k]
      have hsum_r : Summable (fun n : ℕ => wt n *
          ∫ z : K, ‖∫ x : K, (w : K → ℂ) x * φ n (x⁻¹ * z) ∂μ‖ ^ 2 ∂μ) := by
        set Iw : ℝ := ∫ x : K, ‖(w : K → ℂ) x‖ ∂μ
        exact Summable.of_nonneg_of_le
          (fun n => mul_nonneg (hwt_pos n).le (integral_nonneg fun _ => sq_nonneg _))
          (fun n => mul_le_mul_of_nonneg_left ((integral_mono_of_nonneg
            (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const (Iw ^ 2))
            (Eventually.of_forall fun z => pow_le_pow_left₀ (norm_nonneg _)
              ((norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
                (Eventually.of_forall fun _ => norm_nonneg _) hw1.norm
                (Eventually.of_forall fun x => by
                  dsimp only; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
                    ((ContinuousMap.norm_coe_le_norm (φ n) _).trans (hφ_le n))))) 2)).trans_eq
            (by simp [M, mul_comm])) (hwt_pos n).le)
          (hwt_sum.mul_right (Iw ^ 2 * M))
      have hre : (∑' n : ℕ, wt n *
          ∫ z : K, ‖∫ x : K, (w : K → ℂ) x * φ n (x⁻¹ * z) ∂μ‖ ^ 2 ∂μ) = 0 := by
        simpa only [← Complex.ofReal_mul, ← Complex.ofReal_tsum, Complex.ofReal_re,
          Complex.zero_re] using congr_arg Complex.re htot
      have hall0 : ∀ n : ℕ, (∫ x : K, (w : K → ℂ) x * φ n x⁻¹ ∂μ) = 0 := fun n => by
        have ht0 : wt n * ∫ z : K, ‖∫ x : K, (w : K → ℂ) x * φ n (x⁻¹ * z) ∂μ‖ ^ 2 ∂μ = 0 :=
          le_antisymm (hre ▸ hsum_r.le_tsum n fun m _ =>
            mul_nonneg (hwt_pos m).le (integral_nonneg fun _ => sq_nonneg _))
            (mul_nonneg (hwt_pos n).le (integral_nonneg fun _ => sq_nonneg _))
        have hi0 : (∫ z : K, ‖∫ x : K, (w : K → ℂ) x * φ n (x⁻¹ * z) ∂μ‖ ^ 2 ∂μ) = 0 :=
          (mul_eq_zero.mp ht0).resolve_left (hwt_pos n).ne'
        let ψ : K → ℂ := fun z => ∫ x : K, (w : K → ℂ) x * φ n (x⁻¹ * z) ∂μ
        have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun z₀ =>
          continuousAt_of_dominated (bound := fun x => ‖(w : K → ℂ) x‖)
            (Eventually.of_forall fun z => hw1.aestronglyMeasurable.mul
              ((φ n).continuous.comp (continuous_inv.mul continuous_const)).aestronglyMeasurable)
            (Eventually.of_forall fun z => Eventually.of_forall fun x => by
              rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
                ((ContinuousMap.norm_coe_le_norm (φ n) _).trans (hφ_le n)))
            hw1.norm
            (Eventually.of_forall fun x => (continuous_const.mul
              ((φ n).continuous.comp (continuous_const.mul continuous_id))).continuousAt)
        have hae0 : (fun z : K => ‖ψ z‖ ^ 2) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
            ((hψc.norm.pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))).mp hi0
        have h1 : ‖ψ 1‖ ^ 2 = 0 := congr_fun
          ((hψc.norm.pow 2).ae_eq_iff_eq μ continuous_const |>.mp hae0) 1
        simpa [ψ] using norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
      have hcont_orth : ∀ f : C(K, ℂ), @inner ℂ _ _ (f.toLp 2 μ ℂ) w = 0 := fun f => by
        by_cases hf0 : ‖f‖ = 0
        · simp [norm_eq_zero.mp hf0]
        · have hfp : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
          let g : C(K, ℂ) := ⟨fun x => ((‖f‖ : ℝ) : ℂ)⁻¹ * star (f x⁻¹),
            continuous_const.mul (continuous_star.comp (f.continuous.comp continuous_inv))⟩
          have hg1 : ‖g‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun x => by
            simp only [g, ContinuousMap.coe_mk, norm_mul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hfp.le, norm_star]
            exact inv_mul_le_one_of_le₀ (ContinuousMap.norm_coe_le_norm f x⁻¹) hfp.le
          have hgw : (∫ x : K, (w : K → ℂ) x * g x⁻¹ ∂μ) = 0 := by
            refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
              (norm_nonneg _))
            rw [zero_add]
            set Iw : ℝ := 1 + ∫ x : K, ‖(w : K → ℂ) x‖ ∂μ
            have hIwp : 0 < Iw := add_pos_of_pos_of_nonneg zero_lt_one
              (integral_nonneg fun _ => norm_nonneg _)
            obtain ⟨n, hn⟩ := hφ_approx g hg1 (ε / Iw) (div_pos hε hIwp)
            have hsub : (∫ x : K, (w : K → ℂ) x * g x⁻¹ ∂μ) =
                ∫ x : K, (w : K → ℂ) x * (g x⁻¹ - φ n x⁻¹) ∂μ := by
              have hig : Integrable (fun x : K => (w : K → ℂ) x * g x⁻¹) μ :=
                hw1.norm.mono' (hw1.aestronglyMeasurable.mul
                  (g.continuous.comp continuous_inv).aestronglyMeasurable)
                  (Eventually.of_forall fun x => by
                    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
                      ((ContinuousMap.norm_coe_le_norm g _).trans hg1))
              have hiφ : Integrable (fun x : K => (w : K → ℂ) x * φ n x⁻¹) μ :=
                hw1.norm.mono' (hw1.aestronglyMeasurable.mul
                  ((φ n).continuous.comp continuous_inv).aestronglyMeasurable)
                  (Eventually.of_forall fun x => by
                    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
                      ((ContinuousMap.norm_coe_le_norm (φ n) _).trans (hφ_le n)))
              simp_rw [mul_sub]; rw [integral_sub hig hiφ, hall0 n, sub_zero]
            rw [hsub]
            refine (norm_integral_le_integral_norm _).trans ?_
            calc ∫ x : K, ‖(w : K → ℂ) x * (g x⁻¹ - φ n x⁻¹)‖ ∂μ
                ≤ ∫ x : K, ‖(w : K → ℂ) x‖ * (ε / Iw) ∂μ :=
                  integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                    (hw1.norm.mul_const _) (Eventually.of_forall fun x => by
                      dsimp only; rw [norm_mul]
                      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                      rw [norm_sub_rev]
                      exact (ContinuousMap.norm_coe_le_norm (φ n - g) x⁻¹).trans hn.le)
              _ ≤ ε := by
                  rw [integral_mul_const]
                  exact (mul_le_mul_of_nonneg_right (by dsimp [Iw]; linarith)
                    (div_pos hε hIwp).le).trans_eq (mul_div_cancel₀ ε hIwp.ne')
          have heq : @inner ℂ _ _ (f.toLp 2 μ ℂ) w =
              ((‖f‖ : ℝ) : ℂ) * ∫ x : K, (w : K → ℂ) x * g x⁻¹ ∂μ := by
            rw [L2.inner_def, ← integral_const_mul]
            refine integral_congr_ae ((ContinuousMap.coeFn_toAEEqFun μ f).mono fun x hx => ?_)
            have hfx : (f.toLp 2 μ ℂ : K → ℂ) x = f x := hx
            simp only [RCLike.inner_apply, hfx, g, ContinuousMap.coe_mk, inv_inv, RCLike.star_def]
            rw [← mul_assoc, mul_comm ((‖f‖ : ℝ) : ℂ), mul_assoc,
              mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hfp.ne')]
          rw [heq, hgw, mul_zero]
      have : TopologicalSpace.MetrizableSpace K :=
        TopologicalSpace.metrizableSpace_of_t3_secondCountable K
      have hdense : DenseRange (ContinuousMap.toLp 2 μ ℂ : C(K, ℂ) → Lp ℂ 2 μ) :=
        ContinuousMap.toLp_denseRange _ _ _ ENNReal.ofNat_ne_top
      have hcl : IsClosed {z : Lp ℂ 2 μ | @inner ℂ _ _ z w = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hall : ∀ z : Lp ℂ 2 μ, @inner ℂ _ _ z w = 0 := fun z =>
        hcl.closure_subset_iff.mpr (by rintro _ ⟨f, rfl⟩; exact hcont_orth f) (hdense z)
      exact (inner_self_eq_zero.mp (hall w))
    obtain ⟨y, hy, z, hz, rfl⟩ := S.topologicalClosure.exists_add_mem_mem_orthogonal u
    rw [horth_zero z hz, add_zero]; exact hy
  · -- Part 2: Linear independence of {k · v : k ∈ K}
    rw [linearIndependent_iff']
    intro s c hsc
    let F : K → ℂ := fun x => ∑ k ∈ s, c k * v₀ (k⁻¹ * x)
    have hFc : Continuous F := continuous_finsetSum s fun k _ =>
      continuous_const.mul (v₀.continuous.comp (continuous_const.mul continuous_id))
    have hFae : F =ᵐ[μ] 0 := by
      have h0 :
          ((∑ k ∈ s, c k • OMA.S_mo_309564.leftRegular μ k v : Lp ℂ 2 μ) : K → ℂ) =ᵐ[μ] 0 := by
        rw [hsc]; exact Lp.coeFn_zero ℂ 2 μ
      have hsum_ae : ∀ r : Finset K,
          ((∑ k ∈ r, c k • OMA.S_mo_309564.leftRegular μ k v : Lp ℂ 2 μ) : K → ℂ) =ᵐ[μ]
            fun x => ∑ k ∈ r, c k * v₀ (k⁻¹ * x) := fun r => by
        classical
        refine Finset.induction_on r
          (by filter_upwards [Lp.coeFn_zero ℂ 2 μ] with _ hx; exact hx)
          fun a t hat ih => ?_
        rw [Finset.sum_insert hat]
        filter_upwards [Lp.coeFn_add (c a • OMA.S_mo_309564.leftRegular μ a v)
          (∑ k ∈ t, c k • OMA.S_mo_309564.leftRegular μ k v),
          Lp.coeFn_smul (c a) (OMA.S_mo_309564.leftRegular μ a v), hlr_ae a, ih]
          with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_insert hat]
      exact (hsum_ae s).symm.trans h0
    have hF0 : ∀ x : K, F x = 0 := congr_fun ((hFc.ae_eq_iff_eq μ continuous_const).mp hFae)
    have hquad : (∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * v₀ (j⁻¹ * i)) = 0 := by
      have : (∑ i ∈ s, star (c i) * F i) = 0 := by simp [hF0]
      rw [← this]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F, Finset.mul_sum, mul_assoc]
    have htsum0 : (∑' n : ℕ, wt n *
        ∫ z : K, ‖∑ j ∈ s, c j * φ n (j⁻¹ * z)‖ ^ 2 ∂μ) = 0 := by
      have h1 : (∑' n : ℕ, ((wt n : ℝ) : ℂ) *
          (∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * autoCorr μ (φ n) (j⁻¹ * i))) = 0 := by
        rw [← hquad]
        have hs1 : ∀ i j : K, Summable (fun n : ℕ =>
            star (c i) * c j * (((wt n : ℝ) : ℂ) * autoCorr μ (φ n) (j⁻¹ * i))) :=
          fun i j => (hterm_sum (j⁻¹ * i)).mul_left _
        calc (∑' n : ℕ, ((wt n : ℝ) : ℂ) *
              (∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * autoCorr μ (φ n) (j⁻¹ * i)))
            = ∑' n : ℕ, ∑ i ∈ s, ∑ j ∈ s,
                star (c i) * c j * (((wt n : ℝ) : ℂ) * autoCorr μ (φ n) (j⁻¹ * i)) :=
              tsum_congr fun n => by
                simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ i ∈ s, ∑' n : ℕ, ∑ j ∈ s,
                star (c i) * c j * (((wt n : ℝ) : ℂ) * autoCorr μ (φ n) (j⁻¹ * i)) :=
              (Summable.tsum_finsetSum (f := fun i n => ∑ j ∈ s,
                star (c i) * c j * (((wt n : ℝ) : ℂ) * autoCorr μ (φ n) (j⁻¹ * i)))
                fun i _ => summable_sum fun j _ => hs1 i j)
          _ = ∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * v₀ (j⁻¹ * i) :=
              Finset.sum_congr rfl fun i _ => by
                rw [Summable.tsum_finsetSum (f := fun j n =>
                  star (c i) * c j * (((wt n : ℝ) : ℂ) * autoCorr μ (φ n) (j⁻¹ * i)))
                  fun j _ => hs1 i j]
                exact Finset.sum_congr rfl fun j _ => tsum_mul_left
      simp_rw [autoCorr_gram] at h1
      simpa only [← Complex.ofReal_mul, ← Complex.ofReal_tsum, Complex.ofReal_re,
        Complex.zero_re] using congr_arg Complex.re h1
    have hsr : Summable (fun n : ℕ => wt n *
        ∫ z : K, ‖∑ j ∈ s, c j * φ n (j⁻¹ * z)‖ ^ 2 ∂μ) := by
      set C : ℝ := ∑ j ∈ s, ‖c j‖
      exact Summable.of_nonneg_of_le
        (fun n => mul_nonneg (hwt_pos n).le (integral_nonneg fun _ => sq_nonneg _))
        (fun n => mul_le_mul_of_nonneg_left ((integral_mono_of_nonneg
          (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const (C ^ 2))
          (Eventually.of_forall fun z => pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
              rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
                ((ContinuousMap.norm_coe_le_norm (φ n) _).trans (hφ_le n)))) 2)).trans_eq
          (by simp [M, mul_comm])) (hwt_pos n).le)
        (hwt_sum.mul_right (C ^ 2 * M))
    have heval0 : ∀ n : ℕ, (∑ j ∈ s, c j * φ n j⁻¹) = 0 := fun n => by
      have ht : wt n * ∫ z : K, ‖∑ j ∈ s, c j * φ n (j⁻¹ * z)‖ ^ 2 ∂μ = 0 :=
        le_antisymm (htsum0 ▸ hsr.le_tsum n fun m _ =>
          mul_nonneg (hwt_pos m).le (integral_nonneg fun _ => sq_nonneg _))
          (mul_nonneg (hwt_pos n).le (integral_nonneg fun _ => sq_nonneg _))
      have hi : (∫ z : K, ‖∑ j ∈ s, c j * φ n (j⁻¹ * z)‖ ^ 2 ∂μ) = 0 :=
        (mul_eq_zero.mp ht).resolve_left (hwt_pos n).ne'
      have hgc : Continuous (fun z : K => ‖∑ j ∈ s, c j * φ n (j⁻¹ * z)‖ ^ 2) :=
        (continuous_finsetSum s fun j _ => continuous_const.mul
          ((φ n).continuous.comp (continuous_const.mul continuous_id))).norm.pow 2
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        (hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hi
      have h1 : ‖∑ j ∈ s, c j * φ n (j⁻¹ * 1)‖ ^ 2 = 0 :=
        congr_fun ((hgc.ae_eq_iff_eq μ continuous_const).mp hae) 1
      simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hfeval : ∀ f : C(K, ℂ), ‖f‖ ≤ 1 → (∑ j ∈ s, c j * f j⁻¹) = 0 := fun f hf => by
      refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
        (norm_nonneg _))
      rw [zero_add]
      set C : ℝ := 1 + ∑ j ∈ s, ‖c j‖
      have hCp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      obtain ⟨n, hn⟩ := hφ_approx f hf (ε / C) (div_pos hε hCp)
      have hsub : (∑ j ∈ s, c j * f j⁻¹) = ∑ j ∈ s, c j * (f j⁻¹ - φ n j⁻¹) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, heval0 n, sub_zero]
      rw [hsub]
      refine (norm_sum_le _ _).trans ?_
      calc (∑ j ∈ s, ‖c j * (f j⁻¹ - φ n j⁻¹)‖)
          ≤ ∑ j ∈ s, ‖c j‖ * (ε / C) := Finset.sum_le_sum fun j _ => by
              rw [norm_mul, norm_sub_rev]
              exact mul_le_mul_of_nonneg_left
                ((ContinuousMap.norm_coe_le_norm (φ n - f) j⁻¹).trans hn.le) (norm_nonneg _)
        _ ≤ ε := by
            rw [← Finset.sum_mul]
            exact (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
              (div_pos hε hCp).le).trans_eq (mul_div_cancel₀ ε hCp.ne')
    intro i hi
    classical
    let A : Set K := ({i⁻¹} : Set K)
    let E : Set K := ((s.erase i).image Inv.inv : Set K)
    have hdisj : Disjoint A E := Set.disjoint_singleton_left.mpr fun hm => by
      rcases Finset.mem_image.mp hm with ⟨j, hj, hji⟩
      exact (Finset.mem_erase.mp hj).1 (inv_injective hji)
    obtain ⟨u, huE, huA, hu01⟩ := exists_continuous_zero_one_of_isClosed
      (Finset.finite_toSet _).isClosed isClosed_singleton hdisj.symm
    let f : C(K, ℂ) := ⟨fun x => ((u x : ℝ) : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
    have hf1 : ‖f‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun x => by
      simp only [f, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_of_nonneg (hu01 x).1]
      exact (hu01 x).2
    have h0 := hfeval f hf1
    rw [← Finset.add_sum_erase s _ hi] at h0
    have hA1 : f i⁻¹ = 1 := by simp [f, huA (Set.mem_singleton i⁻¹)]
    have hE0 : ∑ j ∈ s.erase i, c j * f j⁻¹ = 0 := Finset.sum_eq_zero fun j hj => by
      have : f j⁻¹ = 0 := by simp [f, huE (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj))]
      rw [this, mul_zero]
    simpa [hA1, hE0] using h0

end Mo309564

theorem OMA.solution : type_of% @OMA.S_mo_309564.main := by
  intro d K _ _ _ _ _ _ _ _ _ μ _
  have : SecondCountableTopology K := Mo309564.secondCountable_of_compact_charted d K
  exact Mo309564.exists_cyclic_linearIndependent K μ
