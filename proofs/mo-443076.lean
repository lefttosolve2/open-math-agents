import OMAStatements.S_mo_443076

namespace OMA.S_mo_443076

open Set TopologicalSpace Topology

lemma gen_spec {α : Type*} (g : Set (Set α)) (p q : α) (h : ∀ S ∈ g, p ∈ S → q ∈ S)
    (S : Set α) (hS : IsOpen[generateFrom g] S) (hp : p ∈ S) : q ∈ S := by
  induction hS with
  | basic s hs => exact h s hs hp
  | univ => trivial
  | inter s t _ _ ihs iht => exact ⟨ihs hp.1, iht hp.2⟩
  | sUnion F _ ih =>
    obtain ⟨T, hT, hpT⟩ := hp
    exact ⟨T, hT, ih T hT hpT⟩

lemma graph_eq (X : Type*) [TopologicalSpace X] (τ : TopologicalSpace Bool) :
    graphTopology X τ = generateFrom (graphOpen '' {W : Set (X × Bool) |
      IsOpen[@instTopologicalSpaceProd X Bool _ τ] W}) := rfl

lemma viet_key (X : Type*) [TopologicalSpace X] (S : Set (Set X))
    (hS : IsOpen[TopologicalSpace.vietoris X] S) :
    univ ∈ S → (∃ F : Set X, F.Finite ∧ ∀ s, F ⊆ s → s ∈ S) ∧
      ∀ x : X, IsOpen ({x} : Set X) ∨ ({x}ᶜ ∈ S) := by
  induction hS with
  | basic s hs =>
    intro hu
    rcases hs with ⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩
    · have : U = univ := univ_subset_iff.mp hu
      subst this
      exact ⟨⟨∅, finite_empty, fun s _ => subset_univ s⟩, fun x => Or.inr (subset_univ _)⟩
    · obtain ⟨y, -, hy⟩ := hu
      refine ⟨⟨{y}, finite_singleton y, fun s hs => ⟨y, hs rfl, hy⟩⟩, fun x => ?_⟩
      by_cases hV' : V = {x}
      · subst hV'; exact Or.inl hV
      · right
        have : ∃ z ∈ V, z ≠ x := by
          by_contra hc
          push Not at hc
          apply hV'
          ext z
          constructor
          · intro hz; exact hc z hz
          · intro hz; rw [mem_singleton_iff.mp hz]; rw [← hc y hy]; exact hy
        obtain ⟨z, hz, hzx⟩ := this
        exact ⟨z, hzx, hz⟩
  | univ =>
    intro _
    exact ⟨⟨∅, finite_empty, fun s _ => trivial⟩, fun x => Or.inr trivial⟩
  | inter s t _ _ ihs iht =>
    intro hu
    obtain ⟨⟨F, hF, hFs⟩, hs⟩ := ihs hu.1
    obtain ⟨⟨G, hG, hGt⟩, ht⟩ := iht hu.2
    refine ⟨⟨F ∪ G, hF.union hG, fun r hr => ⟨hFs r (subset_union_left.trans hr),
      hGt r (subset_union_right.trans hr)⟩⟩, fun x => ?_⟩
    rcases hs x with h | h
    · exact Or.inl h
    rcases ht x with h' | h'
    · exact Or.inl h'
    exact Or.inr ⟨h, h'⟩
  | sUnion F _ ih =>
    intro hu
    obtain ⟨T, hT, huT⟩ := hu
    obtain ⟨⟨G, hG, hGt⟩, ht⟩ := ih T hT huT
    refine ⟨⟨G, hG, fun r hr => ⟨T, hT, hGt r hr⟩⟩, fun x => ?_⟩
    rcases ht x with h | h
    · exact Or.inl h
    · exact Or.inr ⟨T, hT, h⟩

lemma viet_univ (X : Type*) [TopologicalSpace X]
    (h : IsOpen[TopologicalSpace.vietoris X] {univ}) : Finite X ∧ DiscreteTopology X := by
  obtain ⟨⟨F, hF, hFs⟩, hd⟩ := viet_key X _ h rfl
  have hFu : F = univ := mem_singleton_iff.mp (hFs F subset_rfl)
  refine ⟨?_, ?_⟩
  · rw [hFu] at hF; exact finite_univ_iff.mp hF
  · rw [discreteTopology_iff_isOpen_singleton]
    intro x
    rcases hd x with h | h
    · exact h
    · exfalso
      have : ({x}ᶜ : Set X) = univ := mem_singleton_iff.mp h
      have hx : x ∈ ({x}ᶜ : Set X) := by rw [this]; trivial
      exact hx rfl

lemma viet_discrete (X : Type*) [TopologicalSpace X] [Finite X] [DiscreteTopology X] :
    TopologicalSpace.vietoris X = ⊥ := by
  let _ := TopologicalSpace.vietoris X
  have : DiscreteTopology (Set X) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro A
    have : ({A} : Set (Set X)) = A.powerset ∩ ⋂ x ∈ A, {s | (s ∩ {x}).Nonempty} := by
      ext s
      simp only [mem_singleton_iff, mem_inter_iff, mem_powerset_iff, mem_iInter, mem_ofPred_eq,
        inter_singleton_nonempty]
      constructor
      · rintro rfl; exact ⟨subset_rfl, fun x hx => hx⟩
      · rintro ⟨h1, h2⟩; exact Subset.antisymm h1 h2
    rw [this]
    exact (isOpen_discrete A).powerset_vietoris.inter
      (A.toFinite.isOpen_biInter fun x _ =>
        vietoris.isOpen_inter_nonempty_of_isOpen (isOpen_discrete _))
  exact this.eq_bot


lemma slice (X : Type*) [TopologicalSpace X] (τ : TopologicalSpace Bool) (W : Set (X × Bool))
    (hW : IsOpen[@instTopologicalSpaceProd X Bool _ τ] W) (z : X) :
    IsOpen[τ] ((fun b => (z, b)) ⁻¹' W) := by
  let _ := τ
  exact hW.preimage (by fun_prop)

lemma graph_univ (X : Type*) [TopologicalSpace X] (τ : TopologicalSpace Bool)
    (h : IsOpen[τ] {true}) : IsOpen[graphTopology X τ] {univ} := by
  let _ := τ
  rw [graph_eq]
  apply isOpen_generateFrom_of_mem
  refine ⟨univ ×ˢ {true}, isOpen_univ.prod h, ?_⟩
  ext A
  constructor
  · rintro ⟨-, h2⟩
    exact eq_univ_of_forall fun x => by
      by_contra hx
      simpa using h2 x hx
  · rintro rfl
    exact ⟨fun _ _ => ⟨trivial, rfl⟩, fun x hx => absurd trivial hx⟩

lemma viet_le_imp (X : Type*) [TopologicalSpace X] (τ : TopologicalSpace Bool)
    (h : IsOpen[τ] {true}) (hle : TopologicalSpace.vietoris X ≤ graphTopology X τ) :
    Finite X ∧ DiscreteTopology X :=
  viet_univ X (TopologicalSpace.le_def.mp hle _ (graph_univ X τ h))

lemma viet_le_of (X : Type*) [TopologicalSpace X] (t : TopologicalSpace (Set X))
    (h : Finite X ∧ DiscreteTopology X) : TopologicalSpace.vietoris X ≤ t := by
  obtain ⟨h1, h2⟩ := h
  rw [viet_discrete X]; exact bot_le

lemma le_of_empty (X : Type*) [IsEmpty X] (t s : TopologicalSpace (Set X)) : t ≤ s := by
  rw [TopologicalSpace.le_def]
  intro U _
  have hs : ∀ A : Set X, A = ∅ := fun A => eq_empty_of_isEmpty A
  by_cases hU : (∅ : Set X) ∈ U
  · have : U = univ := eq_univ_of_forall fun A => by rw [hs A]; exact hU
    rw [this]; exact @isOpen_univ _ t
  · have : U = ∅ := eq_empty_of_forall_notMem fun A hA => hU (by rw [← hs A]; exact hA)
    rw [this]; exact @isOpen_empty _ t

lemma empty_of_le (X : Type*) [TopologicalSpace X] (τ : TopologicalSpace Bool)
    (hτ : ∀ U, IsOpen[τ] U → false ∈ U → true ∈ U)
    (hle : graphTopology X τ ≤ TopologicalSpace.vietoris X) : IsEmpty X := by
  by_contra hne
  rw [not_isEmpty_iff] at hne
  obtain ⟨x⟩ := hne
  have h0 : IsOpen[TopologicalSpace.vietoris X] ({∅} : Set (Set X)) := by
    let _ := TopologicalSpace.vietoris X
    rw [← powerset_empty]; exact isOpen_empty.powerset_vietoris
  have h1 := TopologicalSpace.le_def.mp hle _ h0
  rw [graph_eq] at h1
  have := gen_spec _ (∅ : Set X) univ ?_ _ h1 rfl
  · have hx : x ∈ (univ : Set X) := trivial
    rw [mem_singleton_iff.mp this] at hx; exact hx
  · rintro S ⟨W, hW, rfl⟩ ⟨-, h2⟩
    refine ⟨fun z _ => ?_, fun z hz => absurd trivial hz⟩
    exact hτ _ (slice X τ W hW z) (h2 z (notMem_empty z))

end OMA.S_mo_443076

open OMA.S_mo_443076 Set TopologicalSpace Topology in
theorem OMA.solution : type_of% @OMA.S_mo_443076.main := by
  intro X _
  have hbot : IsOpen[(⊥ : TopologicalSpace Bool)] {true} := isOpen_discrete (α := Bool) _
  have hsier : IsOpen[sierpinski] {true} := fun _ => rfl
  have hsierτ : ∀ U, IsOpen[sierpinski] U → false ∈ U → true ∈ U := fun U hU => hU
  have htopτ : ∀ U, IsOpen[(⊤ : TopologicalSpace Bool)] U → false ∈ U → true ∈ U := by
    intro U hU hf
    rcases (TopologicalSpace.isOpen_top_iff U).mp hU with rfl | rfl
    · exact hf.elim
    · trivial
  refine ⟨⟨?_, ?_⟩, ⟨viet_le_imp X ⊥ hbot, viet_le_of X _⟩,
    ⟨fun h => empty_of_le X _ hsierτ h, fun _ => le_of_empty X _ _⟩,
    ⟨viet_le_imp X _ hsier, viet_le_of X _⟩,
    ⟨fun h => empty_of_le X _ htopτ h, fun _ => le_of_empty X _ _⟩, ?_⟩
  · -- non-T1 direction
    intro hle
    rw [t1Space_iff_specializes_imp_eq]
    intro x y hxy
    by_contra hne
    let _ := TopologicalSpace.vietoris X
    have h0 : IsOpen {A : Set X | (A ∩ univ).Nonempty} :=
      vietoris.isOpen_inter_nonempty_of_isOpen isOpen_univ
    have h1 := TopologicalSpace.le_def.mp hle _ h0
    rw [graph_eq] at h1
    have := gen_spec _ ({x} : Set X) ∅ ?_ _ h1 (by simp)
    · simp at this
    · rintro S ⟨W, hW, rfl⟩ ⟨-, h2⟩
      refine ⟨fun z hz => absurd hz (notMem_empty z), fun z _ => ?_⟩
      by_cases hz : z = x
      · subst hz
        let _ : TopologicalSpace Bool := ⊥
        have hyW : (y, false) ∈ W := h2 y (fun h => hne (mem_singleton_iff.mp h).symm)
        exact (hxy.prod (specializes_refl false)).mem_open hW hyW
      · exact h2 z hz
  · -- T1 direction
    intro hT1
    rw [graph_eq]
    let _ : TopologicalSpace Bool := ⊥
    have : DiscreteTopology Bool := ⟨rfl⟩
    show _ ≤ generateFrom _
    rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro s (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩)
    · apply isOpen_generateFrom_of_mem
      refine ⟨U ×ˢ {true} ∪ univ ×ˢ {false},
        (hU.prod (isOpen_discrete _)).union (isOpen_univ.prod (isOpen_discrete _)), ?_⟩
      ext A
      simp [graphOpen, subset_def]
    · have : {s : Set X | (s ∩ V).Nonempty} =
          ⋃ x ∈ V, graphOpen (univ ×ˢ {true} ∪ ({x}ᶜ : Set X) ×ˢ {false}) := by
        ext A
        simp [graphOpen, Set.Nonempty]
        constructor
        · rintro ⟨x, hxA, hxV⟩; exact ⟨x, hxV, fun z hz => by rintro rfl; exact hz hxA⟩
        · rintro ⟨x, hxV, h⟩
          refine ⟨x, ?_, hxV⟩
          by_contra hc; exact h x hc rfl
      show IsOpen[generateFrom (graphOpen '' {W : Set (X × Bool) | IsOpen W})]
        {s : Set X | (s ∩ V).Nonempty}
      rw [this]
      refine @isOpen_biUnion (Set X) X (generateFrom _) V _
        (fun x _ => isOpen_generateFrom_of_mem ⟨_, ?_, rfl⟩)
      exact (isOpen_univ.prod (isOpen_discrete _)).union
        (isOpen_compl_singleton.prod (isOpen_discrete _))
  · -- vietoris ≤ graph ⊤
    rw [graph_eq, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro S ⟨W, hW, rfl⟩
    let _ := TopologicalSpace.vietoris X
    have key : ∀ z, ((z, true) ∈ W ↔ (z, false) ∈ W) := by
      intro z
      rcases (TopologicalSpace.isOpen_top_iff _).mp (slice X ⊤ W hW z) with h | h
      · have ht : true ∉ (fun b => (z, b)) ⁻¹' W := by rw [h]; exact notMem_empty _
        have hf : false ∉ (fun b => (z, b)) ⁻¹' W := by rw [h]; exact notMem_empty _
        exact ⟨fun h' => absurd h' ht, fun h' => absurd h' hf⟩
      · have ht : true ∈ (fun b => (z, b)) ⁻¹' W := by rw [h]; trivial
        have hf : false ∈ (fun b => (z, b)) ⁻¹' W := by rw [h]; trivial
        exact ⟨fun _ => hf, fun _ => ht⟩
    by_cases hall : ∀ z, (z, true) ∈ W
    · have : graphOpen W = univ := eq_univ_of_forall fun A =>
        ⟨fun z _ => hall z, fun z _ => (key z).mp (hall z)⟩
      rw [this]; exact @isOpen_univ _ (TopologicalSpace.vietoris X)
    · push Not at hall
      obtain ⟨z, hz⟩ := hall
      have : graphOpen W = ∅ := eq_empty_of_forall_notMem fun A ⟨h1, h2⟩ => by
        by_cases hzA : z ∈ A
        · exact hz (h1 z hzA)
        · exact hz ((key z).mpr (h2 z hzA))
      rw [this]; exact @isOpen_empty _ (TopologicalSpace.vietoris X)

