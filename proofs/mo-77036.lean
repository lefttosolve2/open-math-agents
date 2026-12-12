import OMAStatements.S_mo_77036

/-!
A continuous shift with invariant probability and no ergodic probability.
Credit: @manolosake
Related work: @gabrielmontufar's desk note #1315760 uses a Cantor subspace.
Here we choose the topology directly. All horizontal slices of an open set
are open in the real line and agree almost everywhere. Thus all levels have
the same pushforward probability, even though points are Borel.
-/

open Set MeasureTheory Filter TopologicalSpace

namespace InvariantSlices

structure X where
  base : ℝ
  level : ℕ

def row (n : ℕ) (x : ℝ) : X := ⟨x, n⟩

def shift (p : X) : X := ⟨p.base, p.level + 1⟩

noncomputable def law : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure law := by
  constructor
  simp [law, Real.volume_Ioc]

instance : NullSingletonClass law := by
  unfold law
  infer_instance

-- Only countably many exceptional sets are needed, even for an arbitrary union.
lemma union_le {ι : Type} (U V : ι → Set ℝ) (ho : ∀ i, IsOpen (U i))
    (he : ∀ i, U i =ᵐ[law] V i) : (⋃ i, U i) ≤ᵐ[law] (⋃ i, V i) := by
  obtain ⟨t, ht, h⟩ := isOpen_iUnion_countable U ho
  rw [← h]
  have hall : ∀ᵐ x ∂law, ∀ i ∈ t, (x ∈ U i) = (x ∈ V i) :=
    (ae_ball_iff ht).2 fun i _ => he i
  filter_upwards [hall] with x hx
  intro hmem
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hmem
  exact mem_iUnion.mpr ⟨i, (hx i hi).mp hxi⟩

instance : TopologicalSpace X where
  IsOpen s := (∀ n, IsOpen (row n ⁻¹' s)) ∧
    ∀ n m, (row n ⁻¹' s) =ᵐ[law] (row m ⁻¹' s)
  isOpen_univ := ⟨fun _ => isOpen_univ, fun _ _ => EventuallyEq.rfl⟩
  isOpen_inter _ _ ha hb :=
    ⟨fun n => (ha.1 n).inter (hb.1 n), fun n m => (ha.2 n m).inter (hb.2 n m)⟩
  isOpen_sUnion S hS := by
    have e (n : ℕ) : row n ⁻¹' ⋃₀ S = ⋃ s : S, row n ⁻¹' (s : Set X) := by
      ext x
      simp
    constructor
    · intro n
      rw [e]
      exact isOpen_iUnion fun s => (hS _ s.property).1 n
    · intro n m
      rw [e, e]
      exact EventuallyLE.antisymm
        (union_le _ _ (fun s => (hS _ s.property).1 n) (fun s => (hS _ s.property).2 n m))
        (union_le _ _ (fun s => (hS _ s.property).1 m) (fun s => (hS _ s.property).2 m n))

instance : MeasurableSpace X := borel X
instance : BorelSpace X := ⟨rfl⟩

lemma row_cont (n : ℕ) : Continuous (row n) := continuous_def.2 fun _ hs => hs.1 n

lemma shift_cont : Continuous shift :=
  continuous_def.2 fun _ hs =>
    ⟨fun n => hs.1 (n + 1), fun n m => hs.2 (n + 1) (m + 1)⟩

lemma base_cont : Continuous X.base :=
  continuous_def.2 fun _ hs => ⟨fun _ => hs, fun _ _ => EventuallyEq.rfl⟩

lemma point (a : ℝ) (k : ℕ) : MeasurableSet ({row k a} : Set X) := by
  suffices h : IsOpen ({row k a} : Set X)ᶜ from h.measurableSet.of_compl
  constructor
  · intro n
    by_cases hn : n = k
    · have h : row n ⁻¹' ({row k a} : Set X)ᶜ = {a}ᶜ := by ext; simp [row, hn]
      rw [h]
      exact isClosed_singleton.isOpen_compl
    · have h : row n ⁻¹' ({row k a} : Set X)ᶜ = univ := by ext; simp [row, hn]
      rw [h]
      exact isOpen_univ
  · intro n m
    have h : ∀ᵐ x ∂law, x ≠ a := by simp [ae_iff]
    filter_upwards [h] with x hx
    change (row n x ∉ ({row k a} : Set X)) = (row m x ∉ ({row k a} : Set X))
    simp [row, hx]

lemma same_law (n m : ℕ) : law.map (row n) = law.map (row m) := by
  refine ext_of_generate_finite _ rfl isPiSystem_isOpen ?_ ?_
  · intro s hs
    change IsOpen s at hs
    rw [Measure.map_apply (row_cont n).measurable hs.measurableSet,
      Measure.map_apply (row_cont m).measurable hs.measurableSet]
    exact measure_congr (hs.2 n m)
  · simp [Measure.map_apply (row_cont n).measurable, Measure.map_apply (row_cont m).measurable]

lemma no_mass {ν : Measure X} (hp : MeasurePreserving shift ν ν) (a : ℝ) (n : ℕ) :
    ν {row n a} = 0 := by
  induction n with
  | zero =>
    rw [← hp.measure_preimage (point a 0).nullMeasurableSet]
    have h : shift ⁻¹' {row 0 a} = ∅ := by ext; simp [shift, row]
    rw [h, measure_empty]
  | succ n ih =>
    rw [← hp.measure_preimage (point a (n + 1)).nullMeasurableSet]
    have h : shift ⁻¹' {row (n + 1) a} = {row n a} := by
      ext ⟨x, i⟩
      simp [shift, row]
    rw [h, ih]

end InvariantSlices

open InvariantSlices

theorem OMA.solution : type_of% @OMA.S_mo_77036.main := by
  refine ⟨X, inferInstance, shift, shift_cont, ⟨law.map (row 0), ?_, ?_⟩, ?_⟩
  · exact Measure.isProbabilityMeasure_map (row_cont 0).measurable.aemeasurable
  · refine ⟨shift_cont.measurable, ?_⟩
    rw [Measure.map_map shift_cont.measurable (row_cont 0).measurable]
    exact same_law 1 0
  · rintro ⟨ν, hν, hp, he⟩
    obtain ⟨a, ha⟩ := he.toPreErgodic.ae_eq_const_of_ae_eq_comp base_cont.measurable rfl
    have h : ∀ᵐ p ∂ν, ∀ n : ℕ, p ≠ row n a := by
      refine ae_all_iff.2 fun n => ?_
      simpa [ae_iff] using no_mass hp a n
    obtain ⟨⟨x, i⟩, hx, hi⟩ := (ha.and h).exists
    exact hi i (by change x = a at hx; cases hx; rfl)
