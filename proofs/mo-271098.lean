import OMAStatements.S_mo_271098

open Set Filter Topology
open scoped Pointwise

noncomputable section

namespace OMA.S_mo_271098

private abbrev Bit := ZMod 2
private abbrev Coord := ℕ ⊕ (ℝ × ℕ)
private abbrev Carrier := (ℝ →₀ Bit) × (Coord →₀ Bit)

local instance : TopologicalSpace Bit := ⊥
local instance : DiscreteTopology Bit := ⟨rfl⟩

private def common : (ℝ →₀ Bit) →ₗ[Bit] Bit :=
  Finsupp.linearCombination Bit (fun _ => 1)

private def coordinates : Carrier →+ (Coord → Bit) where
  toFun p a := p.2 a + Sum.elim (fun _ => common p.1) (fun j : ℝ × ℕ => p.1 j.1) a
  map_zero' := by
    funext a
    cases a <;> simp
  map_add' p q := by
    funext a
    cases a <;> simp [add_comm, add_left_comm, add_assoc]

private theorem coordinates_left (p : Carrier) (n : ℕ) :
    coordinates p (.inl n) = p.2 (.inl n) + common p.1 := rfl

private theorem coordinates_right (p : Carrier) (i : ℝ) (n : ℕ) :
    coordinates p (.inr (i, n)) = p.2 (.inr (i, n)) + p.1 i := rfl

local instance : TopologicalSpace Carrier :=
  TopologicalSpace.induced coordinates inferInstance

private theorem coordinates_inducing : IsInducing coordinates := ⟨rfl⟩

local instance : IsTopologicalAddGroup Carrier :=
  coordinates_inducing.topologicalAddGroup coordinates

private theorem evaluation_continuous (a : Coord) : Continuous (fun p : Carrier => coordinates p a) :=
  (continuous_apply a).comp coordinates_inducing.continuous

private theorem finite_support_misses (s : Coord →₀ Bit) (a : ℕ → Coord)
    (ha : Function.Injective a) : ∃ n, s (a n) = 0 := by
  by_contra! h
  apply (Set.infinite_range_of_injective ha)
  refine s.support.finite_toSet.subset ?_
  rintro _ ⟨n, rfl⟩
  exact Finsupp.mem_support_iff.2 (h n)

private theorem coefficients_zero {p : Carrier}
    (h : ∀ i n, coordinates p (.inr (i, n)) = 0) : p.1 = 0 := by
  apply Finsupp.ext
  intro i
  obtain ⟨n, hn⟩ := finite_support_misses p.2 (fun n => .inr (i, n))
    (by intro n m h; simpa using h)
  simpa [coordinates_right, hn] using h i n

private theorem coordinates_injective : Function.Injective coordinates := by
  intro p q hpq
  have h : coordinates (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  have hfst : (p - q).1 = 0 := coefficients_zero (fun i n => congrFun h (.inr (i, n)))
  have hsnd : (p - q).2 = 0 := by
    apply Finsupp.ext
    intro a
    have ha := congrFun h a
    rcases a with n | ⟨i, n⟩ <;>
      simpa [coordinates_left, coordinates_right, hfst] using ha
  exact sub_eq_zero.1 (Prod.ext hfst hsnd)

local instance : T2Space Carrier :=
  (show IsEmbedding coordinates from ⟨coordinates_inducing, coordinates_injective⟩).t2Space

private def finiteVectors : Set Carrier := {p | p.1 = 0}

private def truncate (p : Carrier) (s : Finset Coord) : Carrier := by
  classical
  exact (0, Finsupp.onFinset s (fun a => if a ∈ s then coordinates p a else 0) (by
    intro a ha
    by_contra han
    simp [han] at ha))

private theorem dense_finiteVectors : Dense finiteVectors := by
  classical
  intro p
  have hlim : Tendsto (truncate p) atTop (𝓝 p) := by
    apply coordinates_inducing.tendsto_nhds_iff.2
    apply tendsto_pi_nhds.2
    intro a
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({a} : Finset Coord)] with s hs
    have ha : a ∈ s := hs (Finset.mem_singleton_self a)
    rcases a with n | ⟨i, n⟩ <;>
      simp [truncate, coordinates_left, coordinates_right, ha]
  exact mem_closure_of_tendsto hlim (Eventually.of_forall (fun _ => rfl))

private def unitVector (a : Coord) : Carrier :=
  (0, Finsupp.single a 1)

private theorem unitVector_tendsto : Tendsto unitVector cofinite (𝓝 0) := by
  classical
  apply coordinates_inducing.tendsto_nhds_iff.2
  apply tendsto_pi_nhds.2
  intro a
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_cofinite_ne a] with b hb
  rcases a with n | ⟨i, n⟩ <;>
    simp [unitVector, coordinates_left, coordinates_right, Ne.symm hb]

private def units : Set Carrier := insert 0 (range unitVector)

private def compactStage : ℕ → Set Carrier
  | 0 => {0}
  | n + 1 => units + compactStage n

private theorem compact_stage (n : ℕ) : IsCompact (compactStage n) := by
  induction n with
  | zero => exact isCompact_singleton
  | succ n ih => exact unitVector_tendsto.isCompact_insert_range_of_cofinite.add ih

private theorem stage_subset_finiteVectors (n : ℕ) : compactStage n ⊆ finiteVectors := by
  induction n with
  | zero =>
    intro p hp
    obtain rfl := Set.mem_singleton_iff.1 hp
    rfl
  | succ n ih =>
    rintro p ⟨x, hx, y, hy, rfl⟩
    have hx' : x.1 = 0 := by
      rcases Set.mem_insert_iff.1 hx with rfl | ⟨a, rfl⟩ <;> rfl
    have hy' : y.1 = 0 := ih hy
    change x.1 + y.1 = 0
    rw [hx', hy', add_zero]

private theorem finiteVectors_eq : finiteVectors = ⋃ n, compactStage n := by
  apply subset_antisymm
  · intro p hp
    have hp' : (0, p.2) = p := Prod.ext hp.symm rfl
    rw [← hp']
    generalize p.2 = f
    induction f using Finsupp.induction with
    | zero => exact mem_iUnion.2 ⟨0, rfl⟩
    | single_add a b f _ hb hf =>
      have hb' : b = 1 := (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) b |>.resolve_left hb
      subst b
      obtain ⟨n, hn⟩ := mem_iUnion.1 hf
      exact mem_iUnion.2 ⟨n + 1, unitVector a, mem_insert_of_mem _ ⟨a, rfl⟩, (0, f), hn,
        by simp [unitVector]⟩
  · exact iUnion_subset stage_subset_finiteVectors

private theorem finiteVectors_lindelof : IsLindelof finiteVectors := by
  rw [finiteVectors_eq]
  exact isLindelof_iUnion (fun n => (compact_stage n).isLindelof)

private theorem group_star_lindelof : starLindelof Carrier := by
  intro U hU
  refine ⟨finiteVectors, finiteVectors_lindelof, fun x => ?_⟩
  have hx : x ∈ ⋃₀ U := hU.2.symm ▸ mem_univ x
  obtain ⟨s, hs, hxs⟩ := mem_sUnion.1 hx
  exact ⟨s, hs, hxs, dense_finiteVectors.inter_open_nonempty _ (hU.1 s hs) ⟨x, hxs⟩⟩

private def special (i : ℝ) : Carrier := (Finsupp.single i 1, 0)

private theorem special_left (i : ℝ) (n : ℕ) : coordinates (special i) (.inl n) = 1 := by
  simp [coordinates_left, special, common]

private theorem special_right_self (i : ℝ) (n : ℕ) :
    coordinates (special i) (.inr (i, n)) = 1 := by
  simp [coordinates_right, special]

private theorem special_right_other {i j : ℝ} (h : i ≠ j) (n : ℕ) :
    coordinates (special i) (.inr (j, n)) = 0 := by
  simp [coordinates_right, special, Ne.symm h]

private def cylinder (a : Coord) (s : Set Bit) : Set Carrier := {p | coordinates p a ∈ s}

private theorem cylinder_open (a : Coord) (s : Set Bit) : IsOpen (cylinder a s) :=
  (isOpen_discrete s).preimage (evaluation_continuous a)

private theorem special_compl_open : IsOpen (range special)ᶜ := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  by_cases h : ∃ a : ℝ × ℕ, coordinates p (.inr a) ≠ 0
  · obtain ⟨⟨i, n⟩, hn⟩ := h
    let W := cylinder (.inr (i, n)) {0}ᶜ
    have ho : IsOpen (W \ {special i}) :=
      (cylinder_open _ _).sdiff isClosed_singleton
    have hm : p ∈ W \ {special i} :=
      ⟨hn, fun heq => hp ⟨i, (Set.mem_singleton_iff.1 heq).symm⟩⟩
    refine Filter.mem_of_superset (ho.mem_nhds hm) ?_
    rintro _ ⟨hw, hne⟩ ⟨j, rfl⟩
    by_cases heq : j = i
    · exact hne (by simp [heq])
    · exact hw (special_right_other heq n)
  · have hz : p.1 = 0 := coefficients_zero (by
      intro i n
      by_contra hh
      exact h ⟨(i, n), hh⟩)
    obtain ⟨n, hn⟩ := finite_support_misses p.2 Sum.inl Sum.inl_injective
    let W := cylinder (.inl n) {0}
    have hm : p ∈ W := by simp [W, cylinder, coordinates_left, hz, hn]
    refine Filter.mem_of_superset ((cylinder_open _ _).mem_nhds hm) ?_
    rintro _ hy ⟨j, rfl⟩
    simp [cylinder, special_left] at hy

private def privateCylinder (i : ℝ) : Set Carrier := cylinder (.inr (i, 0)) {0}ᶜ

private def badCover : Set (Set Carrier) := insert (range special)ᶜ (range privateCylinder)

private theorem bad_open_cover : openCover badCover := by
  constructor
  · intro s hs
    rcases Set.mem_insert_iff.1 hs with rfl | ⟨i, rfl⟩
    · exact special_compl_open
    · exact cylinder_open _ _
  · apply eq_univ_of_forall
    intro p
    by_cases hp : p ∈ range special
    · obtain ⟨i, rfl⟩ := hp
      exact mem_sUnion.2 ⟨privateCylinder i, mem_insert_of_mem _ ⟨i, rfl⟩,
        by simp [privateCylinder, cylinder, special_right_self]⟩
    · exact mem_sUnion.2 ⟨_, mem_insert _ _, hp⟩

private theorem finite_touched (p : Carrier) : {i | p ∈ privateCylinder i}.Finite := by
  refine (p.1.support.finite_toSet.union
    (p.2.support.finite_toSet.preimage (f := fun i : ℝ => Sum.inr (i, 0)) (by
      intro a _ b _ h
      simpa using h))).subset ?_
  intro i hi
  change coordinates p (.inr (i, 0)) ≠ 0 at hi
  by_contra hout
  have hl : p.1 i = 0 := Finsupp.notMem_support_iff.1 (fun hm => hout (Or.inl hm))
  have hr : p.2 (.inr (i, 0)) = 0 :=
    Finsupp.notMem_support_iff.1 (fun hm => hout (Or.inr hm))
  exact hi (by simp [coordinates_right, hl, hr])

private theorem group_not_star_countable : ¬ starCountable Carrier := by
  intro h
  obtain ⟨K, hK, hstar⟩ := h badCover bad_open_cover
  let T : Set ℝ := ⋃ p ∈ K, {i | p ∈ privateCylinder i}
  have ht : T.Countable := hK.biUnion (fun p _ => (finite_touched p).countable)
  have ht' : T ≠ univ := fun heq => Set.not_countable_univ (heq ▸ ht)
  obtain ⟨i, hi⟩ : ∃ i, i ∉ T := by
    by_contra! hall
    exact ht' (eq_univ_of_forall hall)
  obtain ⟨s, hs, hsi, p, hps, hpK⟩ := hstar (special i)
  rcases Set.mem_insert_iff.1 hs with rfl | ⟨j, rfl⟩
  · exact hsi ⟨i, rfl⟩
  · have hji : j = i := by
      by_contra hne
      exact hsi (special_right_other (Ne.symm hne) 0)
    subst j
    exact hi (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hpK, hps⟩⟩)

local instance : IsTopologicalGroup (Multiplicative Carrier) where
  toContinuousMul := inferInstance
  toContinuousInv := inferInstance

private def groupStructure : Group (Multiplicative Carrier) := inferInstance

private def groupTopology : TopologicalSpace (Multiplicative Carrier) := inferInstance

private theorem group_witness :
    ∃ (G : Type) (grp : Group G) (top : TopologicalSpace G),
      letI := grp
      letI := top
      T2Space G ∧ IsTopologicalGroup G ∧ starLindelof G ∧ ¬ starCountable G := by
  refine ⟨Multiplicative Carrier, groupStructure, groupTopology, ?_⟩
  exact ⟨inferInstanceAs (T2Space Carrier),
    inferInstanceAs (IsTopologicalGroup (Multiplicative Carrier)),
    group_star_lindelof, group_not_star_countable⟩

end OMA.S_mo_271098

theorem OMA.solution : type_of% @OMA.S_mo_271098.main :=
  OMA.S_mo_271098.group_witness
