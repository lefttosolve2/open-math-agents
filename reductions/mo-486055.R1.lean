import OMAStatements.S_mo_486055

-- Reduction mo-486055.R1 of A Borel-measurable function defined on a perfect measure space is Bochner-measurable?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_486055_R1

open MeasureTheory Set
open OMA.S_mo_486055 (IsPerfect)

/-- A perfect measure on a full powerset has at most countably many positive singletons. -/
def H1 : Prop :=
  ∀ (I : Type) (ν : @Measure I ⊤), @IsPerfect I ⊤ ν →
    {i : I | ν {i} ≠ 0}.Countable

/-- A perfect measure on a full powerset that vanishes on singletons vanishes everywhere. -/
def H2 : Prop :=
  ∀ (I : Type) (ν : @Measure I ⊤), @IsPerfect I ⊤ ν →
    (∀ i : I, ν {i} = 0) → ν univ = 0

theorem perfect_map {Ω I : Type} [MeasurableSpace Ω] [MeasurableSpace I]
    {μ : Measure Ω} (hμ : IsPerfect μ) {p : Ω → I} (hp : Measurable p) :
    IsPerfect (μ.map p) := by
  intro g hg A hA
  have hpA : MeasurableSet ((g ∘ p) ⁻¹' A) := hp hA
  obtain ⟨B, hB, hBA, hnull⟩ := hμ (g ∘ p) (hg.comp hp) A hpA
  refine ⟨B, hB, hBA, ?_⟩
  rw [Measure.map_apply hp (hA.diff (hg hB))]
  simpa only [preimage_sdiff, preimage_comp] using hnull

private theorem perfect_restrict {I : Type} [MeasurableSpace I] {ν : Measure I}
    (hν : IsPerfect ν) (T : Set I) : IsPerfect (ν.restrict T) := by
  intro g hg A hA
  obtain ⟨B, hB, hBA, hnull⟩ := hν g hg A hA
  refine ⟨B, hB, hBA, ?_⟩
  rw [Measure.restrict_apply (hA.diff (hg hB))]
  exact measure_mono_null inter_subset_left hnull

private theorem countable_labels (hAtoms : H1) (hDiffuse : H2)
    {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} (hμ : IsPerfect μ)
    {p : Ω → I} (hp : @Measurable Ω I _ ⊤ p) :
    ∃ S : Set I, S.Countable ∧ ∀ᵐ x ∂μ, p x ∈ S := by
  letI : MeasurableSpace I := ⊤
  let ν : Measure I := μ.map p
  have hν : IsPerfect ν := perfect_map hμ hp
  let S : Set I := {i | ν {i} ≠ 0}
  have hS : S.Countable := hAtoms I ν hν
  have hSingle (i : I) : (ν.restrict Sᶜ) {i} = 0 := by
    rw [Measure.restrict_apply (MeasurableSpace.measurableSet_top (s := {i}))]
    by_cases hi : i ∈ S
    · have hempty : ({i} : Set I) ∩ Sᶜ = ∅ := by
        ext j
        simp +contextual [hi]
      simp [hempty]
    · exact measure_mono_null inter_subset_left (not_ne_iff.mp hi)
  have hnull : ν Sᶜ = 0 := by
    simpa only [Measure.restrict_apply_univ] using
      hDiffuse I (ν.restrict Sᶜ) (perfect_restrict hν Sᶜ) hSingle
  refine ⟨S, hS, mem_ae_iff.mpr ?_⟩
  change μ (p ⁻¹' Sᶜ) = 0
  rwa [← Measure.map_apply hp (MeasurableSpace.measurableSet_top (s := Sᶜ))]

private theorem metric_partition (Y : Type) [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {ε : ℝ} (hε : 0 < ε) :
    ∃ label : Y → Y, @Measurable Y Y _ ⊤ label ∧ ∀ y, dist y (label y) < ε := by
  classical
  have hcover : (⋃ i : Y, Metric.ball i ε) = univ :=
    iUnion_eq_univ_iff.mpr fun y => ⟨y, Metric.mem_ball_self hε⟩
  obtain ⟨V, hOpen, hUnion, hFinite, hSmall⟩ :=
    precise_refinement (fun i : Y => Metric.ball i ε) (fun _ => Metric.isOpen_ball) hcover
  let rank : Y ↪ Cardinal := embeddingToCardinal
  let earlier (i : Y) : Set Y := ⋃ j : {j : Y // rank j < rank i}, V j
  let cell (i : Y) : Set Y := V i ∩ (earlier i)ᶜ
  have hEarlier (i : Y) : IsOpen (earlier i) := isOpen_iUnion (fun _ => hOpen _)
  have hasLabel (y : Y) : ∃ i, y ∈ cell i := by
    have wf : WellFounded (fun i j : Y => rank i < rank j) := InvImage.wf rank Cardinal.lt_wf
    obtain ⟨i, hi, hmin⟩ := wf.has_min {i | y ∈ V i} (iUnion_eq_univ_iff.mp hUnion y)
    refine ⟨i, hi, ?_⟩
    intro he
    obtain ⟨j, hj⟩ := mem_iUnion.mp he
    exact hmin j hj j.property
  choose label hLabel using hasLabel
  have hUnique {y i j : Y} (hi : y ∈ cell i) (hj : y ∈ cell j) : i = j := by
    rcases lt_trichotomy (rank i) (rank j) with hij | hij | hji
    · exact False.elim (hj.2 (mem_iUnion.mpr ⟨⟨i, hij⟩, hi.1⟩))
    · exact rank.injective hij
    · exact False.elim (hi.2 (mem_iUnion.mpr ⟨⟨j, hji⟩, hj.1⟩))
  refine ⟨label, ?_, fun y => hSmall (label y) (hLabel y).1⟩
  intro T _
  have hpre : label ⁻¹' T = ⋃ i : T, cell i := by
    ext y
    constructor
    · intro hy
      exact mem_iUnion.mpr ⟨⟨label y, hy⟩, hLabel y⟩
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      change label y ∈ T
      rw [hUnique (hLabel y) hi]
      exact i.property
  rw [hpre]
  choose F hClosed hSub hExhaust _ using fun i => (hOpen i).exists_iUnion_isClosed
  let A (n : ℕ) (i : T) : Set Y := F i n ∩ (earlier i)ᶜ
  have hA (n : ℕ) : IsClosed (⋃ i, A n i) := by
    have hLoc : LocallyFinite (A n) :=
      (hFinite.comp_injective Subtype.val_injective).subset
        fun i => inter_subset_left.trans (hSub i n)
    exact hLoc.isClosed_iUnion fun i => (hClosed i n).inter (hEarlier i).isClosed_compl
  have hEq : (⋃ i : T, cell i) = ⋃ n : ℕ, ⋃ i, A n i := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      have hv : y ∈ ⋃ n, F i n := (hExhaust i).symm ▸ hi.1
      obtain ⟨n, hn⟩ := mem_iUnion.mp hv
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨i, hn, hi.2⟩⟩
    · intro hy
      obtain ⟨n, hy⟩ := mem_iUnion.mp hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨i, hSub i n hi.1, hi.2⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun n => (hA n).measurableSet

theorem main : H1 → H2 → type_of% @OMA.S_mo_486055.main := by
  intro hAtoms hDiffuse Ω _ μ hμ Y _ _ _ _ _ f hf
  have hε (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose label hlabel hdist using fun n : ℕ => metric_partition Y (hε n)
  have hSupport (n : ℕ) : ∃ S : Set Y, S.Countable ∧ ∀ᵐ x ∂μ, label n (f x) ∈ S :=
    countable_labels hAtoms hDiffuse hμ ((hlabel n).comp hf)
  choose S hCount hFull using hSupport
  let C : Set Y := ⋃ n : ℕ, S n
  have hC : C.Countable := countable_iUnion hCount
  refine aestronglyMeasurable_iff_aemeasurable_separable.mpr
    ⟨hf.aemeasurable, closure C, hC.isSeparable.closure, ?_⟩
  filter_upwards [ae_all_iff.mpr hFull] with x hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε'
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε'
  exact ⟨label n (f x), mem_iUnion.mpr ⟨n, hx n⟩, (hdist n (f x)).trans hn⟩

end OMA.R_mo_486055_R1
