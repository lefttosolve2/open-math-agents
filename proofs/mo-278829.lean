import OMAStatements.S_mo_278829

open Set MeasureTheory

namespace DescentTransport

open OMA.S_mo_278829

variable {ι : Type*} [LinearOrder ι]

local instance : TopologicalSpace (Option ι) := ⊥
local instance : DiscreteTopology (Option ι) := ⟨rfl⟩
noncomputable local instance : MetricSpace (ℕ → Option ι) := PiNat.metricSpace
local instance : CompleteSpace (ℕ → Option ι) := PiNat.completeSpace

def treeSet (ι : Type*) [LinearOrder ι] : Set (ℕ → Option ι) :=
  {s | ∀ n b, s (n + 1) = some b → ∃ a, s n = some a ∧ b < a}

abbrev Tree (ι : Type*) [LinearOrder ι] := ↥(treeSet ι)

private theorem treeSet_closed : IsClosed (treeSet ι) := by
  let allowed : Set (Option ι × Option ι) :=
    {p | ∀ b, p.2 = some b → ∃ a, p.1 = some a ∧ b < a}
  have h : treeSet ι = ⋂ n : ℕ, (fun x : ℕ → Option ι => (x n, x (n + 1))) ⁻¹' allowed := by
    ext x
    simp [treeSet, allowed]
  rw [h]
  apply isClosed_iInter
  intro n
  exact (isClosed_discrete allowed).preimage
    ((continuous_apply n).prodMk (continuous_apply (n + 1)))

instance : CompleteSpace (Tree ι) := treeSet_closed.completeSpace_coe

def ended (k : ℕ) : Set (Tree ι) := {x | x.val k = none}

theorem exists_ended [WellFoundedLT ι] (x : Tree ι) : ∃ k, x ∈ ended k := by
  by_contra! hx
  have hs : ∀ k, ∃ a : ι, x.val k = some a := by
    intro k
    cases h : x.val k with
    | none => exact (hx k h).elim
    | some a => exact ⟨a, rfl⟩
  choose a ha using hs
  have hstep (k : ℕ) : a (k + 1) < a k := by
    obtain ⟨b, hb, hlt⟩ := x.property k (a (k + 1)) (ha (k + 1))
    have he : b = a k := Option.some.inj (hb.symm.trans (ha k))
    rwa [he] at hlt
  exact (wellFounded_iff_isEmpty_descending_chain.mp
    (wellFounded_lt : WellFounded ((· < ·) : ι → ι → Prop))).false ⟨a, hstep⟩

private theorem all_none_after (x : Tree ι) {k : ℕ} (hk : x ∈ ended k) :
    ∀ j, k ≤ j → x.val j = none := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hk
  | succ j _ hprev =>
      cases hnow : x.val (j + 1) with
      | none => rfl
      | some b => obtain ⟨a, ha, _⟩ := x.property j b hnow
                  simp [hprev] at ha

theorem discreteTree [WellFoundedLT ι] : DiscreteTopology (Tree ι) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
  obtain ⟨k, hk⟩ := exists_ended x
  have hs : Metric.ball x ((1 / 2 : ℝ) ^ k) = {x} := by
    ext y
    constructor
    · intro hy
      have hxy : dist y.val x.val < (1 / 2 : ℝ) ^ k := hy
      have hprefix (i : ℕ) (hi : i ≤ k) : y.val i = x.val i :=
        PiNat.apply_eq_of_dist_lt hxy hi
      have hyk : y ∈ ended k := (hprefix k le_rfl).trans hk
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      funext i
      rcases le_total i k with hi | hi
      · exact hprefix i hi
      · exact (all_none_after y hyk i hi).trans (all_none_after x hk i hi).symm
    · rintro rfl
      exact Metric.mem_ball_self (by positivity)
  rw [← hs]
  exact Metric.isOpen_ball

instance : MeasurableSpace (Tree ι) := ⊤

theorem treeBorel [WellFoundedLT ι] : BorelSpace (Tree ι) := by
  have := discreteTree (ι := ι)
  exact ⟨(borel_eq_top_of_discrete (α := Tree ι)).symm⟩

theorem tree_dist_le_one (x y : Tree ι) : dist x y ≤ 1 := PiNat.dist_le_one _ _

theorem tree_prefix_dist (x y : Tree ι) (n : ℕ)
    (h : ∀ i < n, x.val i = y.val i) : dist x y ≤ (1 / 2 : ℝ) ^ n :=
  PiNat.mem_cylinder_iff_dist_le.mp (PiNat.mem_cylinder_iff.mpr h)

theorem tree_ended_dist {x y : Tree ι} {k : ℕ} (hx : x ∉ ended k) (hy : y ∈ ended k) :
    (1 / 2 : ℝ) ^ k ≤ dist x y := by
  apply le_of_not_gt
  intro h
  exact hx ((PiNat.apply_eq_of_dist_lt h le_rfl).trans hy)

def root : Tree ι := ⟨fun _ => none, by intro n b h; simp at h⟩

noncomputable def node (l : List ι) : Tree ι := by
  classical
  exact if h : l.Pairwise (fun a b => b < a) then
    ⟨fun n => l[n]?, by
      intro n b hb
      change l[n + 1]? = some b at hb
      have hlt : n + 1 < l.length := by
        by_contra! hn
        simp [List.getElem?_eq_none hn] at hb
      have hn : n < l.length := by omega
      refine ⟨l[n], List.getElem?_eq_getElem hn, ?_⟩
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hb
      exact hb ▸ List.pairwise_iff_getElem.mp h n (n + 1) hn hlt (Nat.lt_succ_self _)⟩
    else root

theorem node_apply {l : List ι} (hl : l.Pairwise (fun a b => b < a)) (i : ℕ) :
    (node l).val i = l[i]? := by simp [node, hl]

end DescentTransport

open Set MeasureTheory Filter
open scoped ENNReal

namespace DescentTransport

open OMA.S_mo_278829

local instance {ι : Type*} : MeasurableSpace (List ι) := ⊤

variable {ι : Type*} [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- The last entry is sampled first. Each preceding entry has the original law. -/
noncomputable def reverseLaw (μ : Measure ι) : ℕ → Measure (List ι)
  | 0 => Measure.dirac []
  | n + 1 => (reverseLaw μ n).bind (fun l => μ.map (fun a => a :: l))

instance reverseLaw_probability (μ : Measure ι) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (reverseLaw μ n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
      refine ⟨?_⟩
      rw [reverseLaw, Measure.bind_apply MeasurableSet.univ AEMeasurable.of_discrete]
      simp [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]

theorem take_map_reverseLaw (μ : Measure ι) [IsProbabilityMeasure μ]
    (n m : ℕ) (hnm : n ≤ m) : (reverseLaw μ m).map (List.take n) = reverseLaw μ n := by
  induction n generalizing m with
  | zero =>
      change (reverseLaw μ m).map (fun _ => []) = Measure.dirac []
      simp [Measure.map_const]
  | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
          have he := ih m (Nat.le_of_succ_le_succ hnm)
          change ((reverseLaw μ m).bind (fun l => μ.map (fun a => a :: l))).map (List.take (n + 1)) =
            (reverseLaw μ n).bind (fun l => μ.map (fun a => a :: l))
          rw [← he]
          ext s hs
          rw [Measure.map_apply Measurable.of_discrete hs,
            Measure.bind_apply MeasurableSet.of_discrete AEMeasurable.of_discrete,
            Measure.bind_apply hs AEMeasurable.of_discrete,
            lintegral_map Measurable.of_discrete Measurable.of_discrete]
          apply lintegral_congr
          intro l
          rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
            Measure.map_apply Measurable.of_discrete hs]
          rfl

variable [LinearOrder ι]

theorem reverseLaw_descends (μ : Measure ι) [IsProbabilityMeasure μ]
    (hμ : ∀ a : ι, μ (Iic a) = 0) (n : ℕ) :
    ∀ᵐ l ∂reverseLaw μ n, l.length = n ∧ l.Pairwise (fun a b => b < a) := by
  have htail (l : List ι) : ∀ᵐ a ∂μ, ∀ b ∈ l, b < a := by
    induction l with
    | nil => simp
    | cons b l ih =>
        have hb : ∀ᵐ a ∂μ, b < a := by
          rw [ae_iff]
          simp only [not_lt]
          exact hμ b
        filter_upwards [hb, ih] with a hab hal x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hab
        · exact hal _ hx
  induction n with
  | zero => simp [reverseLaw]
  | succ n ih =>
      rw [ae_iff, reverseLaw, Measure.bind_apply MeasurableSet.of_discrete AEMeasurable.of_discrete]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ih] with l hl
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      change μ {a | ¬ ((a :: l).length = n + 1 ∧ (a :: l).Pairwise (fun a b => b < a))} = 0
      rw [← ae_iff]
      filter_upwards [htail l] with a ha
      exact ⟨congrArg Nat.succ hl.1, List.pairwise_cons.mpr ⟨ha, hl.2⟩⟩

end DescentTransport

open Set MeasureTheory
open scoped ENNReal

namespace DescentTransport

open OMA.S_mo_278829

universe u

/-- A positive-measure subset, with its induced probability measure on all subsets. -/
noncomputable def normalizeSubset {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : Measure α) (S : Set α) : @Measure S ⊤ :=
  (μ S)⁻¹ • @Measure.comap S α ⊤ _ Subtype.val μ

theorem normalizeSubset_apply {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : Measure α) (S : Set α) (s : Set S) :
    normalizeSubset μ S s = (μ S)⁻¹ * μ (Subtype.val '' s) := by
  let : MeasurableSpace S := ⊤
  rw [normalizeSubset, Measure.smul_apply, smul_eq_mul,
    Measure.comap_apply Subtype.val Subtype.val_injective (fun _ _ => MeasurableSet.of_discrete)
      μ MeasurableSet.of_discrete]

theorem normalizeSubset_univ {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (S : Set α) (hS : μ S ≠ 0) :
    normalizeSubset μ S univ = 1 := by
  rw [normalizeSubset_apply, Set.image_univ, Subtype.range_coe,
    ENNReal.inv_mul_cancel hS (measure_ne_top _ _)]

theorem exists_tail_law (h : HasDiffusePowerSetMeasure.{u}) :
    ∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (μ : @Measure ι ⊤),
      μ univ = 1 ∧ ∀ a : ι, μ (Iic a) = 0 := by
  classical
  obtain ⟨α, μ, hprob, hμ⟩ := h
  obtain ⟨o, hwo⟩ := exists_wellFoundedLT α
  let : LinearOrder α := o
  let : WellFoundedLT α := hwo
  let : MeasurableSpace α := ⊤
  have : IsProbabilityMeasure μ := ⟨hprob⟩
  by_cases hpos : ∃ a : α, μ (Iic a) ≠ 0
  · let B : Set α := {a | μ (Iic a) ≠ 0}
    have hB : B.Nonempty := hpos
    let a := wellFounded_lt.min B hB
    have ha : μ (Iic a) ≠ 0 := wellFounded_lt.min_mem B hB
    have hsmall (b : α) (hb : b < a) : μ (Iic b) = 0 := by
      by_contra h
      exact wellFounded_lt.not_lt_min B h hb
    have hne : μ (Iio a) ≠ 0 := by
      intro haz
      exact ha (Iio_union_right (a := a) ▸ measure_union_null haz (hμ a))
    let ν := normalizeSubset μ (Iio a)
    refine ⟨Iio a, inferInstance, inferInstance, ν, normalizeSubset_univ μ _ hne, ?_⟩
    intro b
    rw [normalizeSubset_apply]
    have hzero : μ (Subtype.val '' (Iic b : Set (Iio a))) = 0 := by
      refine measure_mono_null ?_ (hsmall b.val b.property)
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    rw [hzero, mul_zero]
  · exact ⟨α, o, hwo, μ, hprob, fun a => Classical.not_not.mp (fun ha => hpos ⟨a, ha⟩)⟩

end DescentTransport

open Set MeasureTheory Filter

namespace DescentTransport

open OMA.S_mo_278829

universe u

theorem countable_concentration {α : Type u} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (h : ¬ HasDiffusePowerSetMeasure.{u}) (μ : Measure α) [IsProbabilityMeasure μ] :
    ∃ A : Set α, A.Countable ∧ μ Aᶜ = 0 := by
  let A : Set α := {a | 0 < μ {a}}
  have hA : A.Countable := Measure.countable_meas_pos_of_disjoint_iUnion
    (fun a => measurableSet_singleton a) (fun _ _ hne => Set.disjoint_singleton.mpr hne)
  refine ⟨A, hA, ?_⟩
  by_contra ha
  apply h
  refine ⟨↥(Aᶜ), normalizeSubset μ Aᶜ, normalizeSubset_univ μ _ ha, ?_⟩
  intro b
  have hb : μ {b.val} = 0 := by
    have h0 : ¬ 0 < μ {b.val} := b.property
    exact nonpos_iff_eq_zero.mp (not_lt.mp h0)
  rw [normalizeSubset_apply, Set.image_singleton, hb, mul_zero]

private theorem exists_measurable_near {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (r : ℝ) (hr : 0 < r) :
    ∃ f : X → X, @Measurable X X _ ⊤ f ∧ ∀ x, dist x (f x) < r := by
  classical
  have hc : ⋃ x : X, Metric.ball x r = univ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩⟩
  obtain ⟨U, ho, hup, hf, hsub⟩ := precise_refinement (fun x : X => Metric.ball x r)
    (fun _ => Metric.isOpen_ball) hc
  obtain ⟨o, hwo⟩ := exists_wellFoundedLT X
  let : LinearOrder X := o
  let : WellFoundedLT X := hwo
  have hn (x : X) : {j | x ∈ U j}.Nonempty := by
    have hx : x ∈ ⋃ j, U j := by rw [hup]; trivial
    exact mem_iUnion.mp hx
  let f (x : X) := wellFounded_lt.min {j | x ∈ U j} (hn x)
  have hfm (x : X) : x ∈ U (f x) := wellFounded_lt.min_mem _ (hn x)
  have hmin (x j : X) (hj : x ∈ U j) : f x ≤ j :=
    le_of_not_gt (wellFounded_lt.not_lt_min {i | x ∈ U i} (x := j) hj)
  refine ⟨f, ?_, fun x => hsub (f x) (hfm x)⟩
  intro S _
  choose F hfcl hfsub hFu _ using fun j => (ho j).exists_iUnion_isClosed
  let V (j : X) := ⋃ b : Iio j, U b.val
  have hVo (j) : IsOpen (V j) := isOpen_iUnion fun b => ho b.val
  let C (n : ℕ) (j : X) := if j ∈ S then F j n ∩ (V j)ᶜ else ∅
  have hC (n : ℕ) : IsClosed (⋃ j, C n j) := by
    have hfin : LocallyFinite (C n) := hf.subset fun j => by
      by_cases hj : j ∈ S
      · simpa [C, hj] using (inter_subset_left.trans (hfsub j n) : F j n ∩ (V j)ᶜ ⊆ U j)
      · simp [C, hj]
    apply hfin.isClosed_iUnion
    intro j
    by_cases hj : j ∈ S
    · simp only [C, if_pos hj]
      exact (hfcl j n).inter (hVo j).isClosed_compl
    · simp [C, hj]
  have he : f ⁻¹' S = ⋃ n, ⋃ j, C n j := by
    ext x
    simp only [mem_preimage, mem_iUnion]
    constructor
    · intro hx
      have hx' : x ∈ ⋃ n : ℕ, F (f x) n := (hFu (f x)).symm ▸ hfm x
      obtain ⟨n, hn'⟩ := mem_iUnion.mp hx'
      refine ⟨n, f x, ?_⟩
      simp only [C, if_pos hx, mem_inter_iff, mem_compl_iff]
      refine ⟨hn', ?_⟩
      intro hv
      obtain ⟨b, hb⟩ := mem_iUnion.mp hv
      exact (not_lt_of_ge (hmin x b.val hb)) b.property
    · rintro ⟨n, j, hj⟩
      by_cases hS : j ∈ S
      · simp only [C, if_pos hS, mem_inter_iff, mem_compl_iff] at hj
        have hxU : x ∈ U j := hfsub j n hj.1
        have heq : f x = j := (hmin x j hxU).antisymm (le_of_not_gt fun hlt =>
          hj.2 (mem_iUnion.mpr ⟨⟨f x, hlt⟩, hfm x⟩))
        rwa [heq]
      · simp [C, hS] at hj
  rw [he]
  exact MeasurableSet.iUnion fun n => (hC n).measurableSet

/-- A measure on a metric space with no diffuse power-set measure in the same universe
is concentrated on a closed separable subspace. -/
theorem separable_support {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : ¬ HasDiffusePowerSetMeasure.{u}) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ S : Set X, IsClosed S ∧ TopologicalSpace.IsSeparable S ∧ μ Sᶜ = 0 := by
  classical
  let r (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hr (n) : 0 < r n := by dsimp [r]; positivity
  choose f hf hfnear using fun n => exists_measurable_near (X := X) (r n) (hr n)
  have hcover (n : ℕ) : ∃ A : Set X, A.Countable ∧ μ (f n ⁻¹' Aᶜ) = 0 := by
    let ν : @Measure X ⊤ := @Measure.map X X _ ⊤ (f n) μ
    have : IsProbabilityMeasure ν := ⟨by
      change @Measure.map X X _ ⊤ (f n) μ univ = 1
      rw [@Measure.map_apply X X _ ⊤ μ (f n) (hf n) _ MeasurableSet.univ, preimage_univ, measure_univ]⟩
    obtain ⟨A, hA, hA₀⟩ := @countable_concentration X ⊤ _ h ν inferInstance
    refine ⟨A, hA, ?_⟩
    change @Measure.map X X _ ⊤ (f n) μ Aᶜ = 0 at hA₀
    rwa [@Measure.map_apply X X _ ⊤ μ (f n) (hf n) Aᶜ MeasurableSpace.measurableSet_top] at hA₀
  choose A hA hA₀ using hcover
  let D := ⋃ n, A n
  have hD : D.Countable := Set.countable_iUnion hA
  refine ⟨closure D, isClosed_closure, hD.isSeparable.closure, ?_⟩
  refine measure_mono_null ?_ (measure_iUnion_null hA₀)
  intro x hx
  by_contra! hb
  apply hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hxA : f n x ∈ A n := by
    by_contra h
    exact hb (mem_iUnion.mpr ⟨n, h⟩)
  exact ⟨f n x, mem_iUnion.mpr ⟨n, hxA⟩, (hfnear n x).trans hn⟩

theorem common_separable_support {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : ¬ HasDiffusePowerSetMeasure.{u}) (ν : ℕ → ProbabilityMeasure X) :
    ∃ S : Set X, IsClosed S ∧ TopologicalSpace.IsSeparable S ∧
      ∀ n, (ν n : Measure X) Sᶜ = 0 := by
  choose S _ hsep hmass using fun n => separable_support h (ν n : Measure X)
  refine ⟨closure (⋃ n, S n), isClosed_closure, (TopologicalSpace.IsSeparable.iUnion hsep).closure, ?_⟩
  intro n
  exact measure_mono_null (compl_subset_compl.mpr ((subset_iUnion S n).trans subset_closure)) (hmass n)

end DescentTransport

open Set MeasureTheory Filter
open scoped ENNReal

namespace DescentTransport

open OMA.S_mo_278829

section Witness

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
variable [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

local instance optionDiscreteTop : TopologicalSpace (Option ι) := ⊥
local instance optionDiscrete : DiscreteTopology (Option ι) := ⟨rfl⟩
noncomputable local instance ambientTreeMetric : MetricSpace (ℕ → Option ι) := PiNat.metricSpace
local instance listDiscreteMeasure : MeasurableSpace (List ι) := ⊤

local instance : DiscreteTopology (Tree ι) := discreteTree
local instance : MeasurableSpace (Tree ι × Tree ι) := borel _
local instance : DiscreteMeasurableSpace (Tree ι × Tree ι) := by
  refine ⟨fun s => ?_⟩
  change @MeasurableSet _ (borel (Tree ι × Tree ι)) s
  rw [borel_eq_top_of_discrete]
  exact MeasurableSpace.measurableSet_top

noncomputable def levelLaw (μ : Measure ι) [IsProbabilityMeasure μ] (n : ℕ) : ProbabilityMeasure (Tree ι) :=
  ⟨(reverseLaw μ n).map node, Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable⟩

omit [WellFoundedLT ι] in
@[simp] theorem levelLaw_coe (μ : Measure ι) [IsProbabilityMeasure μ] (n : ℕ) :
    (levelLaw μ n : Measure (Tree ι)) = (reverseLaw μ n).map node := rfl

omit [WellFoundedLT ι] in
private theorem levelLaw_ended_zero (μ : Measure ι) [IsProbabilityMeasure μ]
    (hμ : ∀ a : ι, μ (Iic a) = 0) {k n : ℕ} (hkn : k < n) :
    (levelLaw μ n : Measure (Tree ι)) (ended k) = 0 := by
  rw [levelLaw_coe, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have h : ∀ᵐ l ∂reverseLaw μ n, (node l).val k ≠ none := by
    filter_upwards [reverseLaw_descends μ hμ n] with l hl
    have hk : k < l.length := hl.1.symm ▸ hkn
    simp [node_apply hl.2, List.getElem?_eq_getElem hk]
  rw [ae_iff] at h
  have he : {l : List ι | ¬ (node l).val k ≠ none} = node ⁻¹' ended k := by
    ext l
    simp [ended]
  rwa [he] at h

omit [WellFoundedLT ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem prefix_dist (l : List ι) (hl : l.Pairwise (fun a b => b < a)) (n : ℕ) :
    dist (node (l.take n)) (node l) ≤ (1 / 2 : ℝ) ^ n := by
  apply tree_prefix_dist
  intro i hi
  rw [node_apply (hl.sublist (List.take_sublist n l)), node_apply hl, List.getElem?_take]
  simp [hi]

private theorem w1_level_le (μ : Measure ι) [IsProbabilityMeasure μ]
    (hμ : ∀ a : ι, μ (Iic a) = 0) (n m : ℕ) (h : n ≤ m) :
    wassersteinOne (levelLaw μ n : Measure (Tree ι)) (levelLaw μ m) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ∧
    wassersteinOne (levelLaw μ m : Measure (Tree ι)) (levelLaw μ n) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  let pair (l : List ι) := (node (l.take n), node l)
  let revPair (l : List ι) := (node l, node (l.take n))
  have hmapped : (reverseLaw μ m).map (fun l => node (l.take n)) = (levelLaw μ n : Measure (Tree ι)) := by
    rw [levelLaw_coe, ← take_map_reverseLaw μ n m h, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have hbound (f : List ι → Tree ι × Tree ι)
      (hf : ∀ l, dist (f l).1 (f l).2 = dist (node (l.take n)) (node l)) :
      (∫⁻ p, ENNReal.ofReal (dist p.1 p.2) ∂(reverseLaw μ m).map f) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    rw [lintegral_map Measurable.of_discrete Measurable.of_discrete]
    calc
      _ ≤ ∫⁻ _ : List ι, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ∂reverseLaw μ m := by
        apply lintegral_mono_ae
        filter_upwards [reverseLaw_descends μ hμ m] with l hl
        rw [hf]
        exact ENNReal.ofReal_le_ofReal (prefix_dist l hl.2 n)
      _ = _ := by simp
  constructor
  · apply le_trans (sInf_le ?_) (hbound pair (fun _ => rfl))
    refine ⟨(reverseLaw μ m).map pair, ?_, ?_, rfl⟩
    · rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      exact hmapped
    · rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
  · apply le_trans (sInf_le ?_) (hbound revPair (fun _ => dist_comm _ _))
    refine ⟨(reverseLaw μ m).map revPair, ?_, ?_, rfl⟩
    · rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    · rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      exact hmapped

private theorem w1_level_lower (μ : Measure ι) [IsProbabilityMeasure μ]
    (hμ : ∀ a : ι, μ (Iic a) = 0) (ν : Measure (Tree ι)) (k n : ℕ) (hkn : k < n) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * ν (ended k) ≤
      wassersteinOne (levelLaw μ n : Measure (Tree ι)) ν := by
  let c := ENNReal.ofReal ((1 / 2 : ℝ) ^ k)
  let S : Set (Tree ι × Tree ι) := Prod.snd ⁻¹' ended k
  apply le_sInf
  rintro r ⟨γ, hγ₁, hγ₂, rfl⟩
  have hfst : ∀ᵐ p ∂γ, p.1 ∉ ended k := by
    have h0 := levelLaw_ended_zero μ hμ hkn
    rw [← hγ₁, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at h0
    have he : {p : Tree ι × Tree ι | ¬ p.1 ∉ ended k} = Prod.fst ⁻¹' ended k := by
      ext p
      simp
    rwa [ae_iff, he]
  have hsnd : γ S = ν (ended k) := by
    rw [← hγ₂, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  calc
    _ = ∫⁻ p : Tree ι × Tree ι, S.indicator (fun _ => c) p ∂γ := by
      rw [lintegral_indicator MeasurableSet.of_discrete, lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hsnd]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hfst] with p hp
      by_cases hmem : p ∈ S
      · rw [Set.indicator_of_mem hmem]
        exact ENNReal.ofReal_le_ofReal (tree_ended_dist hp hmem)
      · rw [Set.indicator_of_notMem hmem]
        exact bot_le

theorem levelLaw_cauchy (μ : Measure ι) [IsProbabilityMeasure μ]
    (hμ : ∀ a : ι, μ (Iic a) = 0) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ n m : ℕ, N ≤ n → N ≤ m →
      wassersteinOne (levelLaw μ n : Measure (Tree ι)) (levelLaw μ m) < ε := by
  intro ε hε
  obtain ⟨b, _, hb, hbe⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hb' : 0 < b := ENNReal.ofReal_pos.mp hb
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hb' (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n m hn hm => ?_⟩
  have hsmall (k : ℕ) (hk : N ≤ k) : ENNReal.ofReal ((1 / 2 : ℝ) ^ k) < ε := by
    have hkn : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    exact (ENNReal.ofReal_le_ofReal (hkn.trans hN.le)).trans_lt hbe
  rcases le_total n m with h | h
  · exact (w1_level_le μ hμ n m h).1.trans_lt (hsmall n hn)
  · exact (w1_level_le μ hμ m n h).2.trans_lt (hsmall m hm)

theorem levelLaw_no_limit (μ : Measure ι) [IsProbabilityMeasure μ]
    (hμ : ∀ a : ι, μ (Iic a) = 0) (ν : ProbabilityMeasure (Tree ι)) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ N, ∃ n ≥ N,
      ε ≤ wassersteinOne (levelLaw μ n : Measure (Tree ι)) (ν : Measure (Tree ι)) := by
  have huniv : ⋃ k, (ended k : Set (Tree ι)) = univ := by
    ext x
    simp [exists_ended x]
  have hpos : ∃ k, 0 < (ν : Measure (Tree ι)) (ended k) := by
    by_contra! h
    have hzero : (ν : Measure (Tree ι)) (⋃ k, ended k) = 0 :=
      measure_iUnion_null (fun k => nonpos_iff_eq_zero.mp (h k))
    simp [huniv] at hzero
  obtain ⟨k, hk⟩ := hpos
  refine ⟨ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * (ν : Measure (Tree ι)) (ended k),
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hk.ne', ?_⟩
  intro N
  refine ⟨max N (k + 1), le_max_left _ _, ?_⟩
  exact w1_level_lower μ hμ ν k _ ((Nat.lt_succ_self k).trans_le (le_max_right _ _))

omit [DiscreteMeasurableSpace ι] in
theorem tree_not_separable (μ : Measure ι) [IsProbabilityMeasure μ]
    (hμ : ∀ a : ι, μ (Iic a) = 0) : ¬ TopologicalSpace.SeparableSpace (Tree ι) := by
  have hμ₀ : ∀ a : ι, μ {a} = 0 :=
    fun a => measure_mono_null (Set.singleton_subset_iff.mpr (show a ∈ Iic a from le_rfl)) (hμ a)
  intro hsep
  have : Countable (Tree ι) := TopologicalSpace.separableSpace_iff_countable.mp hsep
  have hnode : Function.Injective (fun a : ι => node [a]) := by
    intro a b h
    have he := congrArg (fun x : Tree ι => x.val 0) h
    simpa [node_apply (show List.Pairwise (fun a b : ι => b < a) [a] by simp),
      node_apply (show List.Pairwise (fun a b : ι => b < a) [b] by simp)] using he
  have : Countable ι := hnode.countable
  have huniv : ⋃ a : ι, ({a} : Set ι) = univ := by ext a; simp
  have hn := measure_iUnion_null hμ₀
  simp [huniv] at hn

theorem levelLaw_lipschitz_obstruction (μ : Measure ι) [IsProbabilityMeasure μ]
    (hμ : ∀ a : ι, μ (Iic a) = 0) (ν : ProbabilityMeasure (Tree ι)) :
    ∃ f : Tree ι → ℝ, LipschitzWith 1 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (0 < ∫ x, f x ∂(ν : Measure (Tree ι))) ∧
      ∃ N : ℕ, ∀ n ≥ N, (∫ x, f x ∂(levelLaw μ n : Measure (Tree ι))) = 0 := by
  classical
  have huniv : ⋃ k, (ended k : Set (Tree ι)) = univ := by
    ext x
    simp [exists_ended x]
  have hpos : ∃ k, 0 < (ν : Measure (Tree ι)) (ended k) := by
    by_contra! h
    have hzero : (ν : Measure (Tree ι)) (⋃ k, ended k) = 0 :=
      measure_iUnion_null (fun k => nonpos_iff_eq_zero.mp (h k))
    simp [huniv] at hzero
  obtain ⟨k, hk⟩ := hpos
  let a := (1 / 2 : ℝ) ^ k
  let f := (ended k : Set (Tree ι)).indicator (fun _ => a)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨f, LipschitzWith.of_dist_le_mul (fun x y => ?_), ?_, ?_, k + 1, ?_⟩
  · simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    by_cases hx : x ∈ ended k <;> by_cases hy : y ∈ ended k
    · simp [f, hx, hy]
    · simpa [f, hx, hy, abs_of_pos ha, a, dist_comm] using tree_ended_dist hy hx
    · simpa [f, hx, hy, abs_of_pos ha, a] using tree_ended_dist hx hy
    · simp [f, hx, hy]
  · intro x
    by_cases hx : x ∈ ended k <;> simp [f, hx, ha.le, ha₁]
  · rw [show f = _ from rfl, integral_indicator_const _ MeasurableSet.of_discrete]
    change 0 < ((ν : Measure (Tree ι)) (ended k)).toReal * a
    exact mul_pos (ENNReal.toReal_pos hk.ne' (measure_ne_top _ _)) ha
  · intro n hn
    rw [show f = _ from rfl, integral_indicator_const _ MeasurableSet.of_discrete]
    change ((levelLaw μ n : Measure (Tree ι)) (ended k)).toReal * a = 0
    rw [levelLaw_ended_zero μ hμ (Nat.lt_of_succ_le hn), ENNReal.toReal_zero, zero_mul]

end Witness

end DescentTransport

section

open Set MeasureTheory OMA.S_mo_278829 DescentTransport
open scoped ENNReal

local instance {ι : Type*} : TopologicalSpace (Option ι) := ⊥
local instance {ι : Type*} : DiscreteTopology (Option ι) := ⟨rfl⟩
noncomputable local instance {ι : Type*} : MetricSpace (ℕ → Option ι) := PiNat.metricSpace

theorem OMA.solution : type_of% @OMA.S_mo_278829.main := by
  constructor
  · intro h
    obtain ⟨ι, o, hwo, μ, hprob, hμ⟩ := exists_tail_law h
    let : LinearOrder ι := o
    let : WellFoundedLT ι := hwo
    let : MeasurableSpace ι := ⊤
    have : IsProbabilityMeasure μ := ⟨hprob⟩
    exact ⟨DescentTransport.Tree ι, inferInstance, inferInstance, treeBorel, inferInstance, tree_not_separable μ hμ,
      tree_dist_le_one, levelLaw μ, levelLaw_cauchy μ hμ, levelLaw_no_limit μ hμ,
      levelLaw_lipschitz_obstruction μ hμ⟩
  · intro h X _ _ _ ν
    exact common_separable_support h ν

end
