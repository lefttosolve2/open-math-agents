import OMAStatements.S_mo_491776
import Mathlib

-- Problem: How to apply Kolmogorov's continuity criterion to a Karhunen–Loève expansion
-- Statement: statements/mo-491776.lean (declaration OMA.S_mo_491776.main)
-- Credit: @mjkang-estrella

open Filter MeasureTheory
open scoped Topology unitInterval

namespace OMA.S_mo_491776

private theorem jointlyMeasurable_version {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Ω → I → ℝ)
    (hCoord : ∀ x, AEMeasurable (fun ω => G ω x) P)
    (hCont : ∀ᵐ ω ∂P, Continuous (G ω)) :
    ∃ J : Ω → I → ℝ, Measurable (Function.uncurry J) ∧ J =ᵐ[P] G := by
  classical
  let q := TopologicalSpace.denseSeq I
  let g (n : ℕ) := (hCoord (q n)).mk (fun ω => G ω (q n))
  have hg (n : ℕ) : Measurable (g n) := (hCoord (q n)).measurable_mk
  have hAgree : ∀ᵐ ω ∂P, ∀ n, g n ω = G ω (q n) :=
    ae_all_iff.mpr fun n => (hCoord (q n)).ae_eq_mk.symm
  -- Outside one measurable null set, the paths are continuous and all dense coordinates agree.
  obtain ⟨bad, hBad, hBadMeas, hBadNull⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (hCont.and hAgree))
  have hGood (ω : Ω) (hω : ω ∉ bad) : Continuous (G ω) ∧ ∀ n, g n ω = G ω (q n) := by
    by_contra h
    exact hω (hBad h)
  let J (ω : Ω) : I → ℝ := if ω ∈ bad then 0 else G ω
  have hContJ (ω : Ω) : Continuous (J ω) := by
    by_cases hω : ω ∈ bad
    · simp only [J, if_pos hω]
      change Continuous (fun _ : I => (0 : ℝ))
      exact continuous_const
    · simpa [J, hω] using (hGood ω hω).1
  have hDenseCoord (n : ℕ) : Measurable (fun ω => J ω (q n)) := by
    have hEq : (fun ω => J ω (q n)) = badᶜ.indicator (g n) := by
      funext ω
      by_cases hω : ω ∈ bad
      · simp [J, hω]
      · simp [J, hω, (hGood ω hω).2 n]
    rw [hEq]
    exact (hg n).indicator hBadMeas.compl
  have hCoordJ (x : I) : Measurable (fun ω => J ω x) := by
    have hx : x ∈ closure (Set.range q) := TopologicalSpace.denseRange_denseSeq I x
    obtain ⟨a, ha, haLim⟩ := mem_closure_iff_seq_limit.mp hx
    refine measurable_of_tendsto_metrizable (f := fun n ω => J ω (a n)) ?_ ?_
    · intro n
      obtain ⟨i, hi⟩ := ha n
      rw [← hi]
      exact hDenseCoord i
    · exact tendsto_pi_nhds.mpr fun ω => ((hContJ ω).tendsto x).comp haLim
  refine ⟨J, ?_, ?_⟩
  · have h : Measurable (Function.uncurry (fun x ω => J ω x)) :=
      measurable_uncurry_of_continuous_of_measurable hContJ hCoordJ
    exact h.comp measurable_swap
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hBadNull] with ω hω
    simp [J, hω]

private theorem toLp_eq_of_two_limits (S : ℕ → C(I, ℝ)) (g : C(I, ℝ))
    (F : Lp ℝ 2 (volume : Measure I))
    (hL2 : Tendsto (fun n => ContinuousMap.toLp 2 (volume : Measure I) ℝ (S n)) atTop (𝓝 F))
    (hPoint : ∀ᵐ x ∂(volume : Measure I), Tendsto (fun n => S n x) atTop (𝓝 (g x))) :
    ContinuousMap.toLp 2 (volume : Measure I) ℝ g = F := by
  have hInMeasureF : TendstoInMeasure (volume : Measure I) (fun n x => S n x) atTop F :=
    TendstoInMeasure.congr_left (fun n => ContinuousMap.coeFn_toLp volume (S n))
      (tendstoInMeasure_of_tendsto_Lp hL2)
  have hInMeasureG : TendstoInMeasure (volume : Measure I) (fun n x => S n x) atTop g :=
    tendstoInMeasure_of_tendsto_ae (fun n => (S n).measurable.aestronglyMeasurable) hPoint
  exact Lp.ext ((ContinuousMap.coeFn_toLp volume g).trans
    (tendstoInMeasure_ae_unique hInMeasureG hInMeasureF))

end OMA.S_mo_491776

theorem OMA.solution : type_of% @OMA.S_mo_491776.main := by
  intro Ω _ P _ η hη f F G hL2 hPoint hCont
  let S (n : ℕ) (ω : Ω) : C(I, ℝ) := ∑ i ∈ Finset.range n, η i ω • f i
  have hEval (n : ℕ) (ω : Ω) (x : I) : S n ω x = ∑ i ∈ Finset.range n, η i ω * f i x := by
    simp only [S, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have hMeas (n : ℕ) : Measurable (fun p : Ω × I => S n p.1 p.2) := by
    simp only [hEval]
    exact Finset.measurable_sum _ fun i _ =>
      ((hη i).comp measurable_fst).mul ((f i).measurable.comp measurable_snd)
  have hPoint' (x : I) : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω x) atTop (𝓝 (G ω x)) := by
    simpa only [hEval] using hPoint x
  have hCoord (x : I) : AEMeasurable (fun ω => G ω x) P :=
    aemeasurable_of_tendsto_metrizable_ae'
      (fun n => ((hMeas n).comp (measurable_id.prodMk measurable_const)).aemeasurable)
      (hPoint' x)
  obtain ⟨J, hJ, hJ_eq⟩ := OMA.S_mo_491776.jointlyMeasurable_version P G hCoord hCont
  have hEvent : MeasurableSet {p : Ω × I | Tendsto (fun n => S n p.1 p.2) atTop (𝓝 (J p.1 p.2))} :=
    measurableSet_tendsto_fun hMeas hJ
  -- Apply Fubini to the convergence event for the jointly measurable version.
  have hSection : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure I),
      Tendsto (fun n => S n ω x) atTop (𝓝 (J ω x)) := by
    apply (Measure.ae_ae_comm hEvent).mpr
    refine Eventually.of_forall fun x => ?_
    filter_upwards [hPoint' x, hJ_eq] with ω hω hEq
    simpa only [hEq] using hω
  filter_upwards [hL2, hCont, hSection, hJ_eq] with ω hL2ω hContω hSectionω hEq
  let g : C(I, ℝ) := ⟨G ω, hContω⟩
  refine ⟨g, OMA.S_mo_491776.toLp_eq_of_two_limits (fun n => S n ω) g (F ω) hL2ω ?_,
    fun _ => rfl⟩
  change ∀ᵐ x ∂(volume : Measure I), Tendsto (fun n => S n ω x) atTop (𝓝 (G ω x))
  simpa only [hEq] using hSectionω
