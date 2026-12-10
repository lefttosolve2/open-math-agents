import OMAStatements.S_mo_468905
import Mathlib

open Filter Metric Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology

namespace OMA.S_mo_468905

variable {Ω X : Type*} [MetricSpace X]

private def openCover (d : ℕ → X) (r : ℝ) (m : ℕ) : Set X :=
  ⋃ j ∈ Iic m, ball (d j) r

private def closedCover (d : ℕ → X) (r : ℝ) (m : ℕ) : Set X :=
  ⋃ j ∈ Iic m, closedBall (d j) r

private theorem isOpen_openCover (d : ℕ → X) (r : ℝ) (m : ℕ) :
    IsOpen (openCover d r m) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

private theorem isClosed_closedCover (d : ℕ → X) (r : ℝ) (m : ℕ) :
    IsClosed (closedCover d r m) :=
  (finite_Iic m).isClosed_biUnion fun _ _ => isClosed_closedBall

private theorem openCover_subset_closedCover (d : ℕ → X) (r : ℝ) (m : ℕ) :
    openCover d r m ⊆ closedCover d r m :=
  iUnion_mono fun _ => iUnion_mono fun _ => ball_subset_closedBall

private theorem exists_openCover_superset (d : ℕ → X) (hd : DenseRange d)
    {r : ℝ} (hr : 0 < r) {s : Set X} (hs : IsCompact s) :
    ∃ m, s ⊆ openCover d r m := by
  classical
  have hcover : s ⊆ ⋃ j, ball (d j) r := by
    intro x _
    exact mem_iUnion.2 (Metric.denseRange_iff.mp hd x r hr)
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover (fun j => ball (d j) r)
    (fun _ => isOpen_ball) hcover
  refine ⟨t.sup id, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (ht hx)
  obtain ⟨hjt, hjx⟩ := mem_iUnion.1 hj
  exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨Finset.le_sup (f := id) hjt, hjx⟩⟩

private theorem closedCover_subset_balls (d : ℕ → X) {r a : ℝ} (hr : r < a)
    (m : ℕ) :
    closedCover d r m ⊆ ⋃ x ∈ d '' Iic m, ball x a := by
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  obtain ⟨hjm, hjx⟩ := mem_iUnion.1 hj
  exact mem_iUnion.2 ⟨d j, mem_iUnion.2
    ⟨⟨j, hjm, rfl⟩, closedBall_subset_ball hr hjx⟩⟩

private theorem isCompact_iInter_closedCover [CompleteSpace X]
    (d : ℕ → X) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (m : ℕ → ℕ) :
    IsCompact (⋂ k, closedCover d (r k) (m k)) := by
  refine TotallyBounded.isCompact_of_isClosed (Metric.totallyBounded_iff.2 ?_)
    (isClosed_iInter fun k => isClosed_closedCover d (r k) (m k))
  intro a ha
  obtain ⟨k, hk⟩ := (hr.eventually_lt_const ha).exists
  exact ⟨d '' Iic (m k), (finite_Iic _).image _,
    (iInter_subset _ k).trans (closedCover_subset_balls d hk _)⟩

-- A closed set hits the intersection exactly when it hits every finite prefix.
private theorem closed_hit_iff [CompleteSpace X] (d : ℕ → X) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (m : ℕ → ℕ) {C : Set X} (hC : IsClosed C) :
    ((⋂ k, closedCover d (r k) (m k)) ∩ C).Nonempty ↔
      ∀ N : ℕ, ∃ x ∈ C, ∀ k : Fin (N + 1), x ∈ closedCover d (r k) (m k) := by
  constructor
  · rintro ⟨x, hx, hxC⟩ N
    exact ⟨x, hxC, fun k => mem_iInter.1 hx k⟩
  · intro h
    choose x hxC hx using h
    have htotal : TotallyBounded (range x) := by
      refine Metric.totallyBounded_iff.2 fun a ha => ?_
      obtain ⟨k, hk⟩ := (hr.eventually_lt_const ha).exists
      let centers := (d '' Iic (m k)) ∪ (x '' Iio k)
      refine ⟨centers, ((finite_Iic _).image _).union ((finite_Iio _).image _), ?_⟩
      rintro _ ⟨N, rfl⟩
      by_cases hN : k ≤ N
      · have hxN : x N ∈ closedCover d (r k) (m k) :=
          hx N ⟨k, Nat.lt_succ_of_le hN⟩
        obtain ⟨y, hy⟩ := mem_iUnion.1 (closedCover_subset_balls d hk _ hxN)
        obtain ⟨hyCenter, hyBall⟩ := mem_iUnion.1 hy
        exact mem_iUnion.2 ⟨y, mem_iUnion.2 ⟨Or.inl hyCenter, hyBall⟩⟩
      · exact mem_iUnion.2 ⟨x N, mem_iUnion.2
          ⟨Or.inr ⟨N, lt_of_not_ge hN, rfl⟩, mem_ball_self ha⟩⟩
    have hcompact := htotal.closure.isCompact_of_isClosed isClosed_closure
    obtain ⟨z, _, φ, hφ, hz⟩ := hcompact.tendsto_subseq fun N =>
      subset_closure (mem_range_self N)
    refine ⟨z, mem_iInter.2 fun k => ?_, hC.mem_of_tendsto hz (.of_forall fun N => hxC (φ N))⟩
    apply (isClosed_closedCover d (r k) (m k)).mem_of_tendsto hz
    filter_upwards [eventually_ge_atTop k] with N hN
    exact hx (φ N) ⟨k, Nat.lt_succ_of_le (hN.trans (hφ.id_le N))⟩

variable [MeasurableSpace Ω]

-- Hitting closed sets determines measurability for the Vietoris Borel structure.
private theorem measurable_of_closed_hits [SecondCountableTopology X] (K : Ω → NonemptyCompacts X)
    (hK : ∀ C : Set X, IsClosed C → MeasurableSet {ω | ((K ω : Set X) ∩ C).Nonempty}) :
    @Measurable Ω (NonemptyCompacts X) _ (borel _) K := by
  have hopen (U : Set X) (hU : IsOpen U) :
      MeasurableSet {ω | ((K ω : Set X) ∩ U).Nonempty} := by
    obtain ⟨F, hF, _, hUnion, _⟩ := hU.exists_iUnion_isClosed
    rw [← hUnion]
    simpa only [inter_iUnion, nonempty_iUnion, ofPred_exists] using
      MeasurableSet.iUnion (fun n => hK (F n) (hF n))
  have hsubset (U : Set X) (hU : IsOpen U) :
      MeasurableSet {ω | (K ω : Set X) ⊆ U} := by
    convert (hK Uᶜ hU.isClosed_compl).compl using 1
    ext ω
    change (K ω : Set X) ⊆ U ↔ ¬((K ω : Set X) ∩ Uᶜ).Nonempty
    constructor
    · intro h ⟨x, hx, hxU⟩
      exact hxU (h hx)
    · intro h x hx
      by_contra hxU
      exact h ⟨x, hx, hxU⟩
  rw [NonemptyCompacts.isTopologicalBasis.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨u, ⟨hu, _, huOpen⟩, rfl⟩
  have hcont := hsubset (⋃₀ u) (isOpen_sUnion huOpen)
  have hhits := hu.measurableSet_biInter (fun U hU => hopen U (huOpen U hU))
  convert hcont.inter hhits using 1
  ext ω
  simp

private theorem measurable_closedCover_intersection [CompleteSpace X]
    [SecondCountableTopology X]
    (d : ℕ → X) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (m : ℕ → Ω → ℕ) (hm : ∀ k, Measurable (m k))
    (K : Ω → NonemptyCompacts X)
    (hK : ∀ ω, (K ω : Set X) = ⋂ k, closedCover d (r k) (m k ω)) :
    @Measurable Ω (NonemptyCompacts X) _ (borel _) K := by
  apply measurable_of_closed_hits
  intro C hC
  have hprefix (N : ℕ) : MeasurableSet {ω | ∃ x ∈ C, ∀ k : Fin (N + 1),
      x ∈ closedCover d (r k) (m k ω)} := by
    let v (ω : Ω) (k : Fin (N + 1)) := m k ω
    let S : Set (Fin (N + 1) → ℕ) :=
      {a | ∃ x ∈ C, ∀ k : Fin (N + 1), x ∈ closedCover d (r k) (a k)}
    exact (measurable_pi_lambda v fun k => hm k) (S.to_countable.measurableSet)
  rw [show {ω | ((K ω : Set X) ∩ C).Nonempty} =
      ⋂ N : ℕ, {ω | ∃ x ∈ C, ∀ k : Fin (N + 1), x ∈ closedCover d (r k) (m k ω)} by
    ext ω
    rw [mem_ofPred_eq, hK, closed_hit_iff d r hr _ hC]
    simp only [mem_iInter, mem_ofPred_eq]]
  exact MeasurableSet.iInter hprefix

private noncomputable def firstSuccess {p : ℕ → Prop} (h : ∃ m, p m) : ℕ := by
  classical
  exact Nat.find h

private theorem measurable_first_success {E : Set Ω} (A : ℕ → Set Ω)
    (hA : ∀ m, MeasurableSet (A m)) (h : ∀ ω : E, ∃ m, ω.1 ∈ A m) :
    Measurable fun ω : E => firstSuccess (h ω) := by
  classical
  apply measurable_to_countable'
  intro m
  have hm (j : ℕ) : MeasurableSet {ω : E | ω.1 ∈ A j} :=
    measurable_subtype_coe (hA j)
  have hprev := (finite_Iio m).measurableSet_biInter (fun j _ => (hm j).compl)
  convert (hm m).inter hprev using 1
  ext ω
  simp [firstSuccess, Nat.find_eq_iff]

end OMA.S_mo_468905

open OMA.S_mo_468905

theorem OMA.solution : type_of% @OMA.S_mo_468905.main := by
  intro Ω X mΩ metricX completeX countableX mX borelX μ hμ P hP hE ε hε
  classical
  let ms : MeasurableSpace (NonemptyCompacts X) := borel _
  let Q (ω : Ω) : Set (ProbabilityMeasure X) :=
    range fun n : ℕ => (⟨P n ω, inferInstance⟩ : ProbabilityMeasure X)
  let E : Set Ω := {ω | IsClosed (Q ω) ∧ IsSeqCompact (Q ω)}
  change MeasurableSet E ∧ μ E = 1 at hE
  let ω₀ := Classical.choice (nonempty_of_isProbabilityMeasure μ)
  have : Nonempty X := nonempty_of_isProbabilityMeasure (P 0 ω₀)
  obtain ⟨d, hd⟩ := exists_dense_seq X
  let r (k : ℕ) : ℝ := (1 / 2) ^ k
  have hr (k : ℕ) : 0 < r k := by
    dsimp [r]
    positivity
  have hr₀ : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let η : ℝ≥0∞ := min (ENNReal.ofReal ε) (2⁻¹)
  have hηε : η ≤ ENNReal.ofReal ε := min_le_left _ _
  have hη : η < 1 := (min_le_right _ _).trans_lt ENNReal.one_half_lt_one
  have hηpos : 0 < η :=
    lt_min (ENNReal.ofReal_pos.mpr hε) (by simp)
  let δ (k : ℕ) : ℝ≥0∞ := η * 2 ^ (-1 - (k : ℤ))
  have hδ (k : ℕ) : 0 < δ k :=
    ENNReal.mul_pos hηpos.ne' (ENNReal.zpow_pos (by norm_num) (by simp) _).ne'
  have hδsum : ∑' k, δ k = η := by
    simp only [δ, ENNReal.tsum_mul_left, ENNReal.tsum_two_zpow_neg_add_one, mul_one]
  -- A successful prefix has small complement mass for every kernel.
  let A (k m : ℕ) : Set Ω := {ω | ∀ n, P n ω (openCover d (r k) m)ᶜ ≤ δ k}
  have hA (k m : ℕ) : MeasurableSet (A k m) := by
    simp only [A, ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le
      ((P n).measurable_coe (isOpen_openCover d (r k) m).measurableSet.compl)
      measurable_const
  have hsuccess (k : ℕ) (ω : E) : ∃ m, ω.1 ∈ A k m := by
    have hω : IsClosed (Q ω.1) ∧ IsSeqCompact (Q ω.1) := ω.2
    have hcompact : IsCompact (closure (Q ω.1)) := by
      rw [hω.1.closure_eq]
      exact hω.2.isCompact
    obtain ⟨C, hC, hmass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_of_isCompact_closure hcompact) (δ k) (hδ k)
    obtain ⟨m, hm⟩ := exists_openCover_superset d hd (hr k) hC
    refine ⟨m, fun n => (measure_mono (compl_subset_compl.mpr hm)).trans ?_⟩
    exact hmass (P n ω.1) ⟨⟨P n ω.1, inferInstance⟩, ⟨n, rfl⟩, rfl⟩
  let m (k : ℕ) (ω : E) := firstSuccess (hsuccess k ω)
  have hm (k : ℕ) : Measurable (m k) :=
    measurable_first_success (A k) (hA k) (hsuccess k)
  have hmok (k : ℕ) (ω : E) : ω.1 ∈ A k (m k ω) := by
    exact Nat.find_spec (hsuccess k ω)
  let F (ω : E) : Set X := ⋂ k, closedCover d (r k) (m k ω)
  have hF (ω : E) : IsClosed (F ω) :=
    isClosed_iInter fun k => isClosed_closedCover d (r k) (m k ω)
  have hmass (ω : E) (n : ℕ) : 1 - η ≤ P n ω.1 (F ω) := by
    have hcompl : P n ω.1 (F ω)ᶜ ≤ η := calc
      _ = P n ω.1 (⋃ k, (closedCover d (r k) (m k ω))ᶜ) := by
        simp only [F, compl_iInter]
      _ ≤ ∑' k, P n ω.1 (closedCover d (r k) (m k ω))ᶜ :=
        measure_iUnion_le _
      _ ≤ ∑' k, δ k := ENNReal.tsum_le_tsum fun k =>
        (measure_mono (compl_subset_compl.mpr (openCover_subset_closedCover d _ _))).trans
          (hmok k ω n)
      _ = η := hδsum
    rw [measure_compl (hF ω).measurableSet (measure_ne_top _ _), measure_univ] at hcompl
    exact tsub_le_iff_tsub_le.mp hcompl
  have hne (ω : E) : (F ω).Nonempty := by
    by_contra h
    have hbound := hmass ω 0
    rw [not_nonempty_iff_eq_empty.mp h, measure_empty] at hbound
    exact (not_le_of_gt (tsub_pos_iff_lt.mpr hη)) hbound
  let K (ω : E) : NonemptyCompacts X :=
    ⟨⟨F ω, isCompact_iInter_closedCover d r hr₀ (fun k => m k ω)⟩, hne ω⟩
  have hK : Measurable K :=
    measurable_closedCover_intersection d r hr₀ m hm K (fun _ => rfl)
  -- Extend by a fixed singleton away from the full-measure event.
  let fallback : NonemptyCompacts X := {d 0}
  refine ⟨fun ω => if h : ω ∈ E then K ⟨ω, h⟩ else fallback,
    hK.dite measurable_const hE.1, ?_⟩
  have hae : ∀ᵐ ω ∂μ, ω ∈ E :=
    (ae_mem_iff_measure_eq hE.1.nullMeasurableSet).2 (hE.2.trans measure_univ.symm)
  filter_upwards [hae] with ω hω n
  rw [dif_pos hω]
  change 1 - ENNReal.ofReal ε ≤ P n ω (F ⟨ω, hω⟩)
  exact (tsub_le_tsub_left hηε 1).trans (hmass ⟨ω, hω⟩ n)
