import OMAStatements.S_mo_443076

namespace OMA.Sol_mo_443076

open Set Topology
open OMA.S_mo_443076 (sierpinski graphOpen graphTopology)

private lemma isEmpty_top_le (X : Type*) [IsEmpty X] (t₁ t₂ : TopologicalSpace (Set X)) :
    t₁ ≤ t₂ := by
  intro U _
  by_cases hU : U.Nonempty
  · have hEq : U = Set.univ := by
      ext A
      simp only [Set.mem_univ, iff_true]
      rcases hU with ⟨B, hB⟩
      exact (Subsingleton.elim B A) ▸ hB
    rw [hEq]
    exact @isOpen_univ (Set X) t₁
  · rw [Set.not_nonempty_iff_eq_empty.mp hU]
    exact @isOpen_empty (Set X) t₁

private lemma graphTopology_anti {X : Type*} [TopologicalSpace X]
    {τ₁ τ₂ : TopologicalSpace Bool} (h : τ₁ ≤ τ₂) :
    graphTopology X τ₁ ≤ graphTopology X τ₂ := by
  apply TopologicalSpace.generateFrom_anti
  rintro _ ⟨W, hW, rfl⟩
  refine ⟨W, ?_, rfl⟩
  have hW2 : ∀ (a : X) (b : Bool), (a, b) ∈ W →
      ∃ u v, IsOpen u ∧ τ₂.IsOpen v ∧ a ∈ u ∧ b ∈ v ∧ u ×ˢ v ⊆ W := by
    let : TopologicalSpace Bool := τ₂
    exact isOpen_prod_iff.mp hW
  change @IsOpen _ (@instTopologicalSpaceProd X Bool _ τ₁) W
  let : TopologicalSpace Bool := τ₁
  rw [isOpen_prod_iff]
  intro a b hab
  obtain ⟨u, v, hu, hv, ha, hb, huv⟩ := hW2 a b hab
  exact ⟨u, v, hu, h v hv, ha, hb, huv⟩

private lemma graphTopology_top_eq (X : Type*) [TopologicalSpace X] :
    graphTopology X ⊤ = ⊤ := by
  refine eq_top_iff.mpr ?_
  intro U hU
  rw [TopologicalSpace.isOpen_top_iff]
  change TopologicalSpace.GenerateOpen _ U at hU
  induction hU with
  | basic s hs =>
    obtain ⟨W, hW, rfl⟩ := hs
    have hWtop : @IsOpen _ (@instTopologicalSpaceProd X Bool _ ⊤) W := hW
    have htf : ∀ x : X, (x, true) ∈ W ↔ (x, false) ∈ W := by
      intro x
      let : TopologicalSpace Bool := ⊤
      have hc : Continuous (fun b : Bool => (x, b)) := continuous_const.prodMk continuous_id
      have ho := hWtop.preimage hc
      rw [TopologicalSpace.isOpen_top_iff] at ho
      rcases ho with ho | ho
      · have h1 : (x, true) ∉ W := fun hm => Set.notMem_empty true (ho ▸ hm)
        have h2 : (x, false) ∉ W := fun hm => Set.notMem_empty false (ho ▸ hm)
        exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
      · have h1 : (x, true) ∈ W := by
          have hm : true ∈ (Set.univ : Set Bool) := Set.mem_univ true
          rwa [← ho] at hm
        have h2 : (x, false) ∈ W := by
          have hm : false ∈ (Set.univ : Set Bool) := Set.mem_univ false
          rwa [← ho] at hm
        exact ⟨fun _ => h2, fun _ => h1⟩
    by_cases hall : ∀ x : X, (x, true) ∈ W
    · right
      ext A
      simp only [graphOpen, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨fun x _ => hall x, fun x _ => (htf x).mp (hall x)⟩
    · left
      ext A
      simp only [graphOpen, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hA
      push Not at hall
      rcases hall with ⟨x, hx⟩
      by_cases hxA : x ∈ A
      · exact (hx (hA x hxA)).elim
      · intro hA'
        exact hx ((htf x).mpr (hA' x hxA))
  | univ => exact Or.inr rfl
  | inter s t _ _ ihs iht =>
    rcases ihs with rfl | rfl <;> rcases iht with rfl | rfl <;> simp
  | sUnion S _ ih =>
    by_cases h : Set.univ ∈ S
    · right
      exact Set.sUnion_eq_univ_iff.mpr fun A => ⟨Set.univ, h, Set.mem_univ A⟩
    · left
      ext A
      simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s hs
      rcases ih s hs with rfl | rfl
      · exact Set.notMem_empty A
      · exact (h hs).elim

private lemma graphTopology_sierpinski_empty_mem {X : Type*} [TopologicalSpace X]
    {U : Set (Set X)} (hU : @IsOpen _ (graphTopology X sierpinski) U) (h0 : (∅ : Set X) ∈ U) :
    U = Set.univ := by
  change TopologicalSpace.GenerateOpen _ U at hU
  induction hU with
  | basic s hs =>
    obtain ⟨W, hW, rfl⟩ := hs
    have h0' : (∅ : Set X) ∈ graphOpen W := h0
    have hWs : @IsOpen _ (@instTopologicalSpaceProd X Bool _ sierpinski) W := hW
    have hfalse : ∀ y : X, (y, false) ∈ W := fun y => h0'.2 y (Set.notMem_empty y)
    have htrue : ∀ y : X, (y, true) ∈ W := by
      intro y
      let : TopologicalSpace Bool := sierpinski
      have hc : Continuous (fun b : Bool => (y, b)) := continuous_const.prodMk continuous_id
      have ho : sierpinski.IsOpen ((fun b : Bool => (y, b)) ⁻¹' W) := hWs.preimage hc
      exact ho (hfalse y)
    ext A
    simp only [graphOpen, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun y _ => htrue y, fun y _ => hfalse y⟩
  | univ => rfl
  | inter s t _ _ ihs iht =>
    rw [ihs h0.1, iht h0.2, Set.univ_inter]
  | sUnion S _ ih =>
    rcases Set.mem_sUnion.mp h0 with ⟨s, hs, hs0⟩
    exact Set.sUnion_eq_univ_iff.mpr fun A => ⟨s, hs, (ih s hs hs0).symm ▸ Set.mem_univ A⟩

private lemma singleton_empty_not_graphTopology_le_vietoris {X : Type*} [TopologicalSpace X]
    (h : graphTopology X sierpinski ≤ TopologicalSpace.vietoris X) : IsEmpty X := by
  by_contra hne
  rw [not_isEmpty_iff] at hne
  obtain ⟨x⟩ := hne
  have ho : @IsOpen _ (graphTopology X sierpinski) {(∅ : Set X)} := by
    let : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
    exact h _ TopologicalSpace.vietoris.isClopen_singleton_empty.isOpen
  have huniv := graphTopology_sierpinski_empty_mem ho rfl
  have hx : ({x} : Set X) ∈ {(∅ : Set X)} := huniv.symm ▸ Set.mem_univ {x}
  exact Set.singleton_ne_empty x (Set.mem_singleton_iff.mp hx)

private lemma graphTopology_bot_le_vietoris_of_t1 {X : Type*} [TopologicalSpace X] [T1Space X] :
    graphTopology X ⊥ ≤ TopologicalSpace.vietoris X := by
  rw [TopologicalSpace.vietoris]
  apply le_generateFrom
  rintro _ (⟨U, hU, rfl⟩ | ⟨V, _, rfl⟩)
  · have heq : U.powerset = graphOpen (U ×ˢ ({true} : Set Bool) ∪ Set.univ ×ˢ ({false} : Set Bool)) := by
      ext A
      simp only [Set.mem_powerset_iff, graphOpen, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, true_and]
      constructor
      · intro hA
        exact ⟨fun x hx => Or.inl ⟨hA hx, trivial⟩, fun _ _ => Or.inr trivial⟩
      · rintro ⟨h1, _⟩ x hx
        rcases h1 x hx with ⟨hxU, _⟩ | hfalse
        · exact hxU
        · cases hfalse
    rw [heq]
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    refine ⟨_, ?_, rfl⟩
    let : TopologicalSpace Bool := ⊥
    exact (hU.prod (isOpen_discrete _)).union (isOpen_univ.prod (isOpen_discrete _))
  · have heq : {s : Set X | (s ∩ V).Nonempty} =
        ⋃ x ∈ V, graphOpen (Set.univ ×ˢ ({true} : Set Bool) ∪ ({x}ᶜ) ×ˢ ({false} : Set Bool)) := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, graphOpen, Set.mem_union,
        Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and, Set.mem_compl_iff]
      constructor
      · rintro ⟨x, hxA, hxV⟩
        refine ⟨x, hxV, fun _ _ => Or.inl trivial, fun y hy => Or.inr ⟨?_, trivial⟩⟩
        intro hyx
        exact hy (hyx.symm ▸ hxA)
      · rintro ⟨x, hxV, _, h2⟩
        refine ⟨x, ?_, hxV⟩
        by_contra hxA
        rcases h2 x hxA with htrue | ⟨hxne, _⟩
        · cases htrue
        · exact hxne rfl
    dsimp only
    rw [heq]
    refine @isOpen_biUnion _ _ (graphTopology X ⊥) _ _ fun x _ => ?_
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    refine ⟨_, ?_, rfl⟩
    let : TopologicalSpace Bool := ⊥
    exact (isOpen_univ.prod (isOpen_discrete _)).union
      ((isClosed_singleton (x := x)).isOpen_compl.prod (isOpen_discrete _))

private lemma t1_of_graphTopology_bot_le_vietoris {X : Type*} [TopologicalSpace X]
    (h : graphTopology X ⊥ ≤ TopologicalSpace.vietoris X) : T1Space X := by
  refine T1Space.mk fun x => ?_
  rw [← isOpen_compl_iff]
  let : TopologicalSpace (Set X) := graphTopology X ⊥
  have hne : IsOpen {A : Set X | (A ∩ Set.univ).Nonempty} :=
    h _ (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen isOpen_univ)
  have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis (t := graphTopology X ⊥) rfl
  have hxmem : ({x} : Set X) ∈ {A : Set X | (A ∩ Set.univ).Nonempty} :=
    ⟨x, Set.mem_singleton x, Set.mem_univ x⟩
  obtain ⟨B, ⟨F, ⟨hFfin, hFsub⟩, rfl⟩, hxB, hBsub⟩ :=
    hbasis.exists_subset_of_mem_open hxmem hne
  have hWex : ∀ S : F, ∃ W : Set (X × Bool),
      @IsOpen _ (@instTopologicalSpaceProd X Bool _ ⊥) W ∧ graphOpen W = S.1 :=
    fun S => hFsub S.2
  choose W hWopen hWeq using hWex
  let V : Set X := ⋂ S : F, {y : X | (y, false) ∈ W S}
  have hVopen : IsOpen V := by
    let : Finite F := hFfin.to_subtype
    refine isOpen_iInter_of_finite fun S => ?_
    let : TopologicalSpace Bool := ⊥
    exact (hWopen S).preimage (continuous_id.prodMk continuous_const)
  have hVeq : V = ({x}ᶜ : Set X) := by
    ext y
    constructor
    · intro hy
      rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hyx
      subst hyx
      have h0 : (∅ : Set X) ∈ ⋂₀ F := by
        intro S hS
        have hSeq : S = graphOpen (W ⟨S, hS⟩) := (hWeq ⟨S, hS⟩).symm
        rw [hSeq]
        refine ⟨fun z hz => (Set.notMem_empty z hz).elim, fun z _ => ?_⟩
        by_cases hzx : z = y
        · exact hzx ▸ (Set.mem_iInter.mp hy ⟨S, hS⟩)
        · have hyS : ({y} : Set X) ∈ graphOpen (W ⟨S, hS⟩) := by
            rw [← hSeq]
            exact hxB S hS
          exact hyS.2 z (fun hz => hzx (Set.mem_singleton_iff.mp hz))
      obtain ⟨z, _, _⟩ := hBsub h0
      exact Set.notMem_empty z ‹_›
    · intro hy
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
      refine Set.mem_iInter.mpr fun S => ?_
      have hxS : ({x} : Set X) ∈ graphOpen (W S) := by
        rw [hWeq S]
        exact hxB S.1 S.2
      exact hxS.2 y (fun hyx => hy (Set.mem_singleton_iff.mp hyx))
  rwa [← hVeq]

private lemma vietoris_eq_bot_of_finite_discrete {X : Type*} [TopologicalSpace X]
    [Finite X] [DiscreteTopology X] : TopologicalSpace.vietoris X = ⊥ := by
  refine eq_bot_iff.mpr fun s _ => ?_
  rw [← Set.biUnion_of_singleton s]
  let : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  refine isOpen_biUnion fun A _ => ?_
  have hA : {A} = A.powerset ∩ ⋂ x ∈ A, {t : Set X | (t ∩ {x}).Nonempty} := by
    ext t
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_powerset_iff, Set.mem_iInter,
      Set.inter_singleton_nonempty]
    constructor
    · rintro rfl
      exact ⟨Subset.rfl, fun x hx => hx⟩
    · rintro ⟨htA, hAt⟩
      exact Subset.antisymm htA fun x hx => hAt x hx
  rw [hA]
  exact (isOpen_discrete A).powerset_vietoris.inter
    ((Set.toFinite A).isOpen_biInter fun x _ =>
      TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (isOpen_discrete {x}))

private lemma finite_discrete_of_vietoris_le_sierpinski {X : Type*} [TopologicalSpace X]
    (h : TopologicalSpace.vietoris X ≤ graphTopology X sierpinski) :
    Finite X ∧ DiscreteTopology X := by
  have huniv_open : @IsOpen _ (graphTopology X sierpinski) {(Set.univ : Set X)} := by
    have heq : {(Set.univ : Set X)} = graphOpen (Set.univ ×ˢ ({true} : Set Bool)) := by
      ext A
      simp only [Set.mem_singleton_iff, graphOpen, Set.mem_ofPred_eq, Set.mem_prod,
        Set.mem_univ, true_and]
      constructor
      · rintro rfl
        exact ⟨fun _ _ => trivial, fun x hx => (hx (Set.mem_univ x)).elim⟩
      · rintro ⟨_, h2⟩
        ext x
        simp only [Set.mem_univ, iff_true]
        by_contra hxA
        have hf : false = true := h2 x hxA
        cases hf
    rw [heq]
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    refine ⟨_, ?_, rfl⟩
    let : TopologicalSpace Bool := sierpinski
    refine isOpen_univ.prod ?_
    show false ∈ ({true} : Set Bool) → true ∈ ({true} : Set Bool)
    intro hf
    cases hf
  have huniv_v : @IsOpen _ (TopologicalSpace.vietoris X) {(Set.univ : Set X)} := h _ huniv_open
  let : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  obtain ⟨B, ⟨u, ⟨hu_fin, hu_open⟩, rfl⟩, huniv_mem, hB_sub⟩ :=
    TopologicalSpace.vietoris.isTopologicalBasis.exists_subset_of_mem_open
      (Set.mem_singleton Set.univ) huniv_v
  have hsing : ∀ x : X, ({x} : Set X) ∈ u := by
    intro x
    have hxc : ({x}ᶜ : Set X) ∉ ({Set.univ} : Set (Set X)) := by
      intro hmem
      have heq : ({x}ᶜ : Set X) = Set.univ := Set.mem_singleton_iff.mp hmem
      have : x ∈ ({x}ᶜ : Set X) := heq.symm ▸ Set.mem_univ x
      exact this rfl
    have hnot : ({x}ᶜ : Set X) ∉ {s ⊆ ⋃₀ u | ∀ U ∈ u, (s ∩ U).Nonempty} :=
      fun hm => hxc (hB_sub hm)
    have hsub : ({x}ᶜ : Set X) ⊆ ⋃₀ u :=
      (Set.subset_univ _).trans huniv_mem.1
    simp only [Set.mem_ofPred_eq, hsub, true_and, not_forall] at hnot
    obtain ⟨U, hUu, hdisj⟩ := hnot
    have hUne : U.Nonempty := by
      obtain ⟨y, _, hyU⟩ := huniv_mem.2 U hUu
      exact ⟨y, hyU⟩
    have hUsub : U ⊆ {x} := by
      intro y hyU
      by_contra hyx
      exact hdisj ⟨y, hyx, hyU⟩
    obtain ⟨y, hyU⟩ := hUne
    have hyx : y = x := Set.mem_singleton_iff.mp (hUsub hyU)
    have hUeq : U = {x} := Subset.antisymm hUsub (Set.singleton_subset_iff.mpr (hyx ▸ hyU))
    exact hUeq ▸ hUu
  refine ⟨?_, ?_⟩
  · have hrange : (Set.range (singleton : X → Set X)).Finite :=
      hu_fin.subset (Set.range_subset_iff.mpr hsing)
    have himg : ((singleton : X → Set X) '' Set.univ).Finite := by
      simpa only [Set.image_univ] using hrange
    have huniv_fin : (Set.univ : Set X).Finite :=
      himg.of_finite_image Set.singleton_injective.injOn
    exact Set.finite_univ_iff.mp huniv_fin
  · exact discreteTopology_iff_isOpen_singleton.mpr fun x => hu_open _ (hsing x)

end OMA.Sol_mo_443076

theorem OMA.solution : type_of% @OMA.S_mo_443076.main := by
  intro X _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨OMA.Sol_mo_443076.t1_of_graphTopology_bot_le_vietoris,
      fun _ => OMA.Sol_mo_443076.graphTopology_bot_le_vietoris_of_t1⟩
  · constructor
    · intro h
      exact OMA.Sol_mo_443076.finite_discrete_of_vietoris_le_sierpinski
        (h.trans (OMA.Sol_mo_443076.graphTopology_anti bot_le))
    · rintro ⟨hfin, hdisc⟩
      rw [OMA.Sol_mo_443076.vietoris_eq_bot_of_finite_discrete]
      exact bot_le
  · constructor
    · exact OMA.Sol_mo_443076.singleton_empty_not_graphTopology_le_vietoris
    · intro hempty
      exact OMA.Sol_mo_443076.isEmpty_top_le X _ _
  · constructor
    · exact OMA.Sol_mo_443076.finite_discrete_of_vietoris_le_sierpinski
    · rintro ⟨hfin, hdisc⟩
      rw [OMA.Sol_mo_443076.vietoris_eq_bot_of_finite_discrete]
      exact bot_le
  · constructor
    · intro h
      exact OMA.Sol_mo_443076.singleton_empty_not_graphTopology_le_vietoris
        ((OMA.Sol_mo_443076.graphTopology_anti le_top).trans h)
    · intro hempty
      exact OMA.Sol_mo_443076.isEmpty_top_le X _ _
  · rw [OMA.Sol_mo_443076.graphTopology_top_eq]
    exact le_top
