import OMAStatements.S_mo_443076

/-!
# Proof of OMA.S_mo_443076.main

Compares the graph topology on `Set X` (induced by characteristic maps `X → Bool`
into discrete `⊥`, `sierpinski`, and indiscrete `⊤`) with `TopologicalSpace.vietoris X`:
- `graphTopology X ⊥ ≤ vietoris X ↔ T1Space X`: upper Vietoris open sets always lie in
  `graphTopology X ⊥`, while lower Vietoris sets require `{x}ᶜ` open (hence `T1Space X`).
- `vietoris X ≤ graphTopology X τ ↔ Finite X ∧ DiscreteTopology X` for `τ ∈ {⊥, sierpinski}`:
  since `{true}` is open in `τ`, `{Set.univ}` is `graphTopology`-open, forcing finitely many
  lower Vietoris generators to equal all singletons `{x}`.
- `graphTopology X sierpinski ≤ vietoris X ↔ IsEmpty X`: every nonempty `graphTopology X sierpinski`
  open set contains `Set.univ`, excluding `{∅}` whenever `Nonempty X`.
- `graphTopology X ⊤` only has `∅` and `Set.univ` open, giving `vietoris X ≤ graphTopology X ⊤`
  unconditionally and `graphTopology X ⊤ ≤ vietoris X ↔ IsEmpty X` from openness of `{∅}`.
-/

namespace OMA.P_mo_443076

open Set OMA.S_mo_443076

private lemma generateOpen_nhd {α : Type*} (S : Set (Set α)) {u : Set α}
    (hu : TopologicalSpace.GenerateOpen S u) :
    ∀ x ∈ u, ∃ F : Finset (Set α), (∀ s ∈ F, s ∈ S) ∧ x ∈ (⋂ s ∈ F, s) ∧
      (⋂ s ∈ F, s) ⊆ u := by
  classical
  induction hu with
  | basic s hs =>
    intro x hx
    refine ⟨{s}, fun t ht => ?_, ?_, ?_⟩
    · rw [Finset.mem_singleton] at ht
      subst ht
      exact hs
    · simpa using hx
    · intro y hy
      simpa using hy
  | univ =>
    intro x _
    exact ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), by simp, fun _ _ => mem_univ _⟩
  | inter u v _ _ ihu ihv =>
    intro x hx
    obtain ⟨Fu, hFuS, hxFu, hFuSub⟩ := ihu x hx.1
    obtain ⟨Fv, hFvS, hxFv, hFvSub⟩ := ihv x hx.2
    refine ⟨Fu ∪ Fv, fun s hs => ?_, ?_, ?_⟩
    · rcases Finset.mem_union.mp hs with h | h
      · exact hFuS s h
      · exact hFvS s h
    · simp only [mem_iInter₂] at hxFu hxFv ⊢
      intro s hs
      rcases Finset.mem_union.mp hs with h | h
      · exact hxFu s h
      · exact hxFv s h
    · intro y hy
      simp only [mem_iInter₂] at hy
      exact ⟨hFuSub (mem_iInter₂.mpr fun s hs => hy s (Finset.mem_union_left _ hs)),
        hFvSub (mem_iInter₂.mpr fun s hs => hy s (Finset.mem_union_right _ hs))⟩
  | sUnion T _ ih =>
    intro x hx
    rcases mem_sUnion.mp hx with ⟨u, huT, hxu⟩
    obtain ⟨F, hFS, hxF, hFsub⟩ := ih u huT x hxu
    exact ⟨F, hFS, hxF, hFsub.trans (subset_sUnion_of_mem huT)⟩

private lemma isOpen_vietoris_powerset {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) :
    @IsOpen (Set X) (TopologicalSpace.vietoris X) (Set.powerset U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨U, hU, rfl⟩)

private lemma isOpen_vietoris_nonempty {X : Type*} [TopologicalSpace X]
    {V : Set X} (hV : IsOpen V) :
    @IsOpen (Set X) (TopologicalSpace.vietoris X) {A : Set X | (A ∩ V).Nonempty} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨V, hV, rfl⟩)

private lemma isOpen_vietoris_singleton_empty {X : Type*} [TopologicalSpace X] :
    @IsOpen (Set X) (TopologicalSpace.vietoris X) ({∅} : Set (Set X)) := by
  have heq : ({∅} : Set (Set X)) = Set.powerset (∅ : Set X) := by
    ext A
    simp
  rw [heq]
  exact isOpen_vietoris_powerset isOpen_empty

private lemma isOpen_vietoris_nonempty_sets {X : Type*} [TopologicalSpace X] :
    @IsOpen (Set X) (TopologicalSpace.vietoris X) {A : Set X | A.Nonempty} := by
  have heq : {A : Set X | A.Nonempty} = {A : Set X | (A ∩ Set.univ).Nonempty} := by
    ext A
    simp
  rw [heq]
  exact isOpen_vietoris_nonempty isOpen_univ

private lemma le_of_isEmpty {X : Type*} [TopologicalSpace X] (_hX : IsEmpty X)
    (τ : TopologicalSpace (Set X)) :
    τ ≤ TopologicalSpace.vietoris X := by
  rw [TopologicalSpace.le_def]
  intro s _
  by_cases hne : s.Nonempty
  · have huniv : s = Set.univ := by
      ext A
      simp only [mem_univ, iff_true]
      rcases hne with ⟨B, hB⟩
      have hAB : A = B := Subsingleton.elim A B
      rwa [hAB]
    rw [huniv]
    exact @isOpen_univ _ τ
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact @isOpen_empty _ τ

private lemma vietoris_le_of_finite_discrete {X : Type*} [TopologicalSpace X]
    (hfin : Finite X) (hdisc : DiscreteTopology X) (τ : TopologicalSpace (Set X)) :
    TopologicalSpace.vietoris X ≤ τ := by
  rw [TopologicalSpace.le_def]
  intro s _
  have hs_union : s = ⋃ A ∈ s, ({A} : Set (Set X)) := by
    ext B
    simp
  rw [hs_union]
  refine @isOpen_biUnion _ _ (TopologicalSpace.vietoris X) _ _ fun A _ => ?_
  have hsingle : ({A} : Set (Set X)) =
      Set.powerset A ∩ ⋂ x : A, {B : Set X | (B ∩ {x.1}).Nonempty} := by
    ext B
    simp only [mem_singleton_iff, mem_inter_iff, mem_powerset_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro rfl
      refine ⟨Subset.rfl, fun x => ⟨x.1, x.2, rfl⟩⟩
    · rintro ⟨hBA, hAB⟩
      refine Subset.antisymm hBA fun x hx => ?_
      obtain ⟨y, hyB, hyx⟩ := hAB ⟨x, hx⟩
      rw [mem_singleton_iff] at hyx
      dsimp only at hyx
      rwa [← hyx]
  rw [hsingle]
  refine @IsOpen.inter _ (TopologicalSpace.vietoris X) _ _
    (isOpen_vietoris_powerset (isOpen_discrete A)) ?_
  let _inst : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  exact isOpen_iInter_of_finite fun x => isOpen_vietoris_nonempty (isOpen_discrete {x.1})

private lemma finite_discrete_of_vietoris_le_graph {X : Type*} [TopologicalSpace X]
    {τ : TopologicalSpace Bool} (htrue : @IsOpen Bool τ {true})
    (hle : TopologicalSpace.vietoris X ≤ graphTopology X τ) :
    Finite X ∧ DiscreteTopology X := by
  let W : Set (X × Bool) := Set.univ ×ˢ ({true} : Set Bool)
  have hW_open : @IsOpen (X × Bool) (@instTopologicalSpaceProd X Bool _ τ) W :=
    @IsOpen.prod _ _ _ τ _ _ isOpen_univ htrue
  have hgraph_open : @IsOpen (Set X) (graphTopology X τ) (graphOpen W) :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨W, hW_open, rfl⟩
  have hgraph_eq : graphOpen W = ({Set.univ} : Set (Set X)) := by
    ext A
    simp only [graphOpen, W, mem_ofPred_eq, mem_prod, mem_univ, mem_singleton_iff, true_and,
      Bool.false_eq_true, imp_false, not_not]
    constructor
    · intro h
      ext x
      simp [h.2 x]
    · rintro rfl
      simp
  rw [hgraph_eq] at hgraph_open
  have hv_open : @IsOpen (Set X) (TopologicalSpace.vietoris X) ({Set.univ} : Set (Set X)) :=
    (TopologicalSpace.le_def.mp hle) _ hgraph_open
  have hgen : TopologicalSpace.GenerateOpen
      (Set.powerset '' {U : Set X | IsOpen U} ∪
        (fun V => {A : Set X | (A ∩ V).Nonempty}) '' {V : Set X | IsOpen V})
      ({Set.univ} : Set (Set X)) :=
    hv_open
  obtain ⟨F, hFS, hxF, hFsub⟩ := generateOpen_nhd _ hgen Set.univ (mem_singleton _)
  have hsingle_open : ∀ x : X, IsOpen ({x} : Set X) ∧
      ({A : Set X | (A ∩ {x}).Nonempty} ∈ F) := by
    intro x
    have hnot : (Set.univ \ {x} : Set X) ∉ ⋂ s ∈ F, s := fun hmem => by
      have heq := hFsub hmem
      rw [mem_singleton_iff] at heq
      have hx_in : x ∈ (Set.univ \ {x} : Set X) := heq.symm.subset (mem_univ x)
      exact hx_in.2 rfl
    simp only [mem_iInter₂, not_forall] at hnot
    obtain ⟨s, hsF, hnot_s⟩ := hnot
    have hmem_s : Set.univ ∈ s := (mem_iInter₂.mp hxF) s hsF
    rcases hFS s hsF with ⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩
    · have huniv : Set.univ ∈ Set.powerset U := hmem_s
      have hsubU : Set.univ \ {x} ⊆ U := sdiff_subset.trans huniv
      exact absurd hsubU hnot_s
    · have hne : (Set.univ ∩ V).Nonempty := hmem_s
      rw [univ_inter] at hne
      have hdisj : ¬ ((Set.univ \ {x}) ∩ V).Nonempty := hnot_s
      have hVsub : V ⊆ {x} := fun y hy => by
        by_contra hyx
        exact hdisj ⟨y, ⟨mem_univ y, hyx⟩, hy⟩
      obtain ⟨y, hy⟩ := hne
      have hyx : y = x := hVsub hy
      subst hyx
      have hVeq : V = {y} := Subset.antisymm hVsub (singleton_subset_iff.mpr hy)
      subst hVeq
      exact ⟨hV, hsF⟩
  have hfin : Finite X := by
    let φ : X → F := fun x => ⟨{A : Set X | (A ∩ {x}).Nonempty}, (hsingle_open x).2⟩
    refine Finite.of_injective φ fun x y hxy => ?_
    have hset : {A : Set X | (A ∩ {x}).Nonempty} = {A : Set X | (A ∩ {y}).Nonempty} :=
      congr_arg Subtype.val hxy
    have hx_mem : ({x} : Set X) ∈ {A : Set X | (A ∩ {x}).Nonempty} := ⟨x, rfl, rfl⟩
    rw [hset] at hx_mem
    obtain ⟨z, hzx, hzy⟩ := hx_mem
    exact (mem_singleton_iff.mp hzx).symm.trans (mem_singleton_iff.mp hzy)
  have hdisc : DiscreteTopology X :=
    discreteTopology_iff_isOpen_singleton.mpr fun x => (hsingle_open x).1
  exact ⟨hfin, hdisc⟩

private lemma part1 {X : Type*} [TopologicalSpace X] :
    graphTopology X ⊥ ≤ TopologicalSpace.vietoris X ↔ T1Space X := by
  constructor
  · intro hle
    refine ⟨fun x => isOpen_compl_iff.mp ?_⟩
    have hv : @IsOpen (Set X) (TopologicalSpace.vietoris X) {A : Set X | A.Nonempty} :=
      isOpen_vietoris_nonempty_sets
    have hg : @IsOpen (Set X) (graphTopology X ⊥) {A : Set X | A.Nonempty} :=
      (TopologicalSpace.le_def.mp hle) _ hv
    obtain ⟨F, hFS, hxF, hFsub⟩ := generateOpen_nhd _ hg {x} (singleton_nonempty x)
    have hnot_empty : (∅ : Set X) ∉ ⋂ s ∈ F, s := fun h => by
      have := hFsub h
      exact not_nonempty_empty this
    simp only [mem_iInter₂, not_forall] at hnot_empty
    obtain ⟨s, hsF, hnot_s⟩ := hnot_empty
    have hmem_s : ({x} : Set X) ∈ s := (mem_iInter₂.mp hxF) s hsF
    obtain ⟨W, hW_open, rfl⟩ := hFS s hsF
    have hnot_all : ¬ ∀ y : X, (y, false) ∈ W := by
      intro hall
      exact hnot_s ⟨fun y hy => False.elim (notMem_empty y hy), fun y _ => hall y⟩
    push Not at hnot_all
    obtain ⟨z, hzW⟩ := hnot_all
    have hxs : ({x} : Set X) ∈ graphOpen W := hmem_s
    have hzx : z = x := by
      by_contra hne
      exact hzW (hxs.2 z hne)
    subst hzx
    have hcompl : ({z}ᶜ : Set X) = (fun y => (y, false)) ⁻¹' W := by
      ext y
      simp only [mem_compl_iff, mem_singleton_iff, mem_preimage]
      constructor
      · intro hy
        exact hxs.2 y hy
      · intro hyW hyz
        subst hyz
        exact hzW hyW
    rw [hcompl]
    let : TopologicalSpace Bool := ⊥
    have hcont : Continuous (fun y : X => (y, false)) := continuous_id.prodMk continuous_const
    exact hW_open.preimage hcont
  · intro hT1
    rw [TopologicalSpace.le_def]
    intro s hs
    change TopologicalSpace.GenerateOpen
        (Set.powerset '' {U : Set X | IsOpen U} ∪
          (fun V => {A : Set X | (A ∩ V).Nonempty}) '' {V : Set X | IsOpen V}) s at hs
    induction hs with
    | basic t ht =>
      rcases ht with ⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩
      · let : TopologicalSpace Bool := ⊥
        let W : Set (X × Bool) := (U ×ˢ {true}) ∪ (Set.univ ×ˢ {false})
        have hW_open : IsOpen W :=
          (hU.prod (isOpen_discrete _)).union (isOpen_univ.prod (isOpen_discrete _))
        have heq : Set.powerset U = graphOpen W := by
          ext A
          simp [graphOpen, W, subset_def]
        rw [heq]
        exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨W, hW_open, rfl⟩
      · have heq : {A : Set X | (A ∩ V).Nonempty} =
            ⋃ (x : X) (_ : x ∈ V), {A : Set X | x ∈ A} := by
          ext A
          simp [Set.Nonempty, and_comm]
        dsimp only
        rw [heq]
        refine @isOpen_biUnion _ _ (graphTopology X ⊥) _ _ fun x _ => ?_
        let : TopologicalSpace Bool := ⊥
        let W : Set (X × Bool) := (Set.univ ×ˢ {true}) ∪ (({x}ᶜ) ×ˢ {false})
        have hW_open : IsOpen W :=
          (isOpen_univ.prod (isOpen_discrete _)).union
            (isOpen_compl_singleton.prod (isOpen_discrete _))
        have heq_x : {A : Set X | x ∈ A} = graphOpen W := by
          ext A
          simp only [mem_ofPred_eq, graphOpen, W]
          constructor
          · intro hxA
            refine ⟨fun y _ => Or.inl ⟨mem_univ y, rfl⟩,
              fun y hyA => Or.inr ⟨fun hyx => hyA ((mem_singleton_iff.mp hyx : y = x) ▸ hxA), rfl⟩⟩
          · rintro ⟨_, h2⟩
            by_contra hxA
            rcases h2 x hxA with ⟨_, htf⟩ | ⟨hne, _⟩
            · exact Bool.false_ne_true htf
            · exact hne rfl
        rw [heq_x]
        exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨W, hW_open, rfl⟩
    | univ => exact @isOpen_univ _ (graphTopology X ⊥)
    | inter _ _ _ _ ih1 ih2 => exact @IsOpen.inter _ (graphTopology X ⊥) _ _ ih1 ih2
    | sUnion _ _ ih => exact @isOpen_sUnion _ (graphTopology X ⊥) _ ih

private lemma part3 {X : Type*} [TopologicalSpace X] :
    graphTopology X sierpinski ≤ TopologicalSpace.vietoris X ↔ IsEmpty X := by
  constructor
  · intro hle
    by_contra hne
    obtain ⟨x₀⟩ := not_isEmpty_iff.mp hne
    have hg : @IsOpen (Set X) (graphTopology X sierpinski) ({∅} : Set (Set X)) :=
      (TopologicalSpace.le_def.mp hle) _ isOpen_vietoris_singleton_empty
    obtain ⟨F, hFS, hxF, hFsub⟩ := generateOpen_nhd _ hg ∅ (mem_singleton _)
    have huniv_in : Set.univ ∈ ⋂ s ∈ F, s := by
      simp only [mem_iInter₂]
      intro s hsF
      have hmem_s : (∅ : Set X) ∈ s := (mem_iInter₂.mp hxF) s hsF
      obtain ⟨W, hW_open, rfl⟩ := hFS s hsF
      have hemp : (∅ : Set X) ∈ graphOpen W := hmem_s
      refine ⟨fun x _ => ?_, fun _ h => absurd (mem_univ _) h⟩
      have hfalse : (x, false) ∈ W := hemp.2 x (notMem_empty x)
      let : TopologicalSpace Bool := sierpinski
      have hcont : Continuous (fun b : Bool => (x, b)) := continuous_const.prodMk continuous_id
      have hslice : IsOpen {b : Bool | (x, b) ∈ W} := hW_open.preimage hcont
      exact hslice hfalse
    have heq := hFsub huniv_in
    rw [mem_singleton_iff] at heq
    have : x₀ ∈ (∅ : Set X) := heq ▸ mem_univ x₀
    exact notMem_empty x₀ this
  · intro hX
    exact le_of_isEmpty hX (graphTopology X sierpinski)

private lemma isOpen_top_bool_iff {U : Set Bool} (hU : @IsOpen Bool ⊤ U) :
    U = ∅ ∨ U = Set.univ := by
  let indiscreteBool : TopologicalSpace Bool :=
    { IsOpen := fun s => s = ∅ ∨ s = Set.univ
      isOpen_univ := Or.inr rfl
      isOpen_inter := fun s t hs ht => by
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
      isOpen_sUnion := fun S hS => by
        by_cases hne : Set.univ ∈ S
        · right; exact eq_univ_of_univ_subset (subset_sUnion_of_mem hne)
        · left
          ext b
          simp only [mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
          intro u huS hbu
          rcases hS u huS with rfl | rfl
          · exact hbu
          · exact hne huS }
  exact (TopologicalSpace.le_def.mp (le_top : indiscreteBool ≤ ⊤)) U hU

private lemma graphTopology_top_eq {X : Type*} [TopologicalSpace X] {s : Set (Set X)}
    (hs : @IsOpen (Set X) (graphTopology X ⊤) s) :
    s = ∅ ∨ s = Set.univ := by
  change TopologicalSpace.GenerateOpen (graphOpen '' {W : Set (X × Bool) |
      @IsOpen (X × Bool) (@instTopologicalSpaceProd X Bool _ ⊤) W}) s at hs
  induction hs with
  | basic t ht =>
    obtain ⟨W, hW_open, rfl⟩ := ht
    by_cases hall : ∀ x : X, (x, true) ∈ W
    · right
      ext A
      simp only [graphOpen, mem_ofPred_eq, mem_univ, iff_true]
      refine ⟨fun x _ => hall x, fun x _ => ?_⟩
      let : TopologicalSpace Bool := ⊤
      have hcont : Continuous (fun b : Bool => (x, b)) := continuous_const.prodMk continuous_id
      have hslice : IsOpen {b : Bool | (x, b) ∈ W} := hW_open.preimage hcont
      rcases isOpen_top_bool_iff hslice with hemp | huniv
      · have : true ∈ (∅ : Set Bool) := hemp ▸ hall x
        exact False.elim this
      · have : false ∈ Set.univ := trivial
        rwa [← huniv] at this
    · left
      push Not at hall
      obtain ⟨x, hxW⟩ := hall
      ext A
      simp only [graphOpen, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨htrue, hfalse⟩
      by_cases hxA : x ∈ A
      · exact hxW (htrue x hxA)
      · have hxf : (x, false) ∈ W := hfalse x hxA
        let : TopologicalSpace Bool := ⊤
        have hcont : Continuous (fun b : Bool => (x, b)) := continuous_const.prodMk continuous_id
        have hslice : IsOpen {b : Bool | (x, b) ∈ W} := hW_open.preimage hcont
        rcases isOpen_top_bool_iff hslice with hemp | huniv
        · have : false ∈ (∅ : Set Bool) := hemp ▸ hxf
          exact False.elim this
        · have : true ∈ Set.univ := trivial
          rw [← huniv] at this
          exact hxW this
  | univ => right; rfl
  | inter u v _ _ ihu ihv =>
    rcases ihu with rfl | rfl <;> rcases ihv with rfl | rfl <;> simp
  | sUnion T _ ih =>
    by_cases hne : ∃ u ∈ T, u = Set.univ
    · right
      obtain ⟨u, huT, rfl⟩ := hne
      exact eq_univ_of_univ_subset (subset_sUnion_of_mem huT)
    · left
      ext A
      simp only [mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro u huT hAu
      rcases ih u huT with hu_eq | hu_eq
      · rw [hu_eq] at hAu
        exact hAu
      · exact hne ⟨u, huT, hu_eq⟩

end OMA.P_mo_443076

open Set OMA.S_mo_443076 OMA.P_mo_443076 in
theorem OMA.solution : type_of% @OMA.S_mo_443076.main := by
  intro X _
  refine ⟨part1, ?_, part3, ?_, ?_, ?_⟩
  · constructor
    · refine finite_discrete_of_vietoris_le_graph ?_
      exact trivial
    · rintro ⟨hfin, hdisc⟩
      exact vietoris_le_of_finite_discrete hfin hdisc (graphTopology X ⊥)
  · constructor
    · refine finite_discrete_of_vietoris_le_graph ?_
      intro _
      exact mem_singleton _
    · rintro ⟨hfin, hdisc⟩
      exact vietoris_le_of_finite_discrete hfin hdisc (graphTopology X sierpinski)
  · constructor
    · intro hle
      by_contra hne
      obtain ⟨x₀⟩ := not_isEmpty_iff.mp hne
      have hg : @IsOpen (Set X) (graphTopology X ⊤) ({∅} : Set (Set X)) :=
        (TopologicalSpace.le_def.mp hle) _ isOpen_vietoris_singleton_empty
      rcases graphTopology_top_eq hg with h1 | h2
      · have : (∅ : Set X) ∈ (∅ : Set (Set X)) := h1 ▸ mem_singleton ∅
        exact this
      · have : ({x₀} : Set X) ∈ ({∅} : Set (Set X)) := h2 ▸ mem_univ _
        rw [mem_singleton_iff] at this
        have hx0 : x₀ ∈ (∅ : Set X) := this ▸ mem_singleton x₀
        exact hx0
    · intro hX
      exact le_of_isEmpty hX (graphTopology X ⊤)
  · rw [TopologicalSpace.le_def]
    intro s hs
    rcases graphTopology_top_eq hs with rfl | rfl
    · exact @isOpen_empty _ (TopologicalSpace.vietoris X)
    · exact @isOpen_univ _ (TopologicalSpace.vietoris X)
