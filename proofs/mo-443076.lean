import OMAStatements.S_mo_443076
import Mathlib

namespace OMA.Aux443076

open Set TopologicalSpace OMA.S_mo_443076

universe u

variable {X : Type u} [TopologicalSpace X]

theorem graphOpen_isOpen (τ : TopologicalSpace Bool) (W : Set (X × Bool))
    (hW : @IsOpen (X × Bool) (@instTopologicalSpaceProd X Bool _ τ) W) :
    @IsOpen (Set X) (graphTopology X τ) (graphOpen W) :=
  isOpen_generateFrom_of_mem ⟨W, hW, rfl⟩

theorem graph_induction (τ : TopologicalSpace Bool) (P : Set (Set X) → Prop)
    (hb : ∀ W : Set (X × Bool), @IsOpen (X × Bool) (@instTopologicalSpaceProd X Bool _ τ) W →
      P (graphOpen W))
    (hu : P univ) (hi : ∀ s t, P s → P t → P (s ∩ t))
    (hs : ∀ K : Set (Set (Set X)), (∀ s ∈ K, P s) → P (⋃₀ K))
    (S : Set (Set X)) (hS : @IsOpen (Set X) (graphTopology X τ) S) : P S := by
  have hS' : GenerateOpen (graphOpen '' {W : Set (X × Bool) |
      @IsOpen (X × Bool) (@instTopologicalSpaceProd X Bool _ τ) W}) S := hS
  clear hS
  induction hS' with
  | basic s h => obtain ⟨W, hW, rfl⟩ := h; exact hb W hW
  | univ => exact hu
  | inter s t _ _ ihs iht => exact hi s t ihs iht
  | sUnion K _ ih => exact hs K ih

theorem slice_right (τ : TopologicalSpace Bool) (W : Set (X × Bool))
    (hW : @IsOpen (X × Bool) (@instTopologicalSpaceProd X Bool _ τ) W) (x : X) :
    @IsOpen Bool τ {b | (x, b) ∈ W} := by
  letI : TopologicalSpace Bool := τ
  exact hW.preimage (Continuous.prodMk_right x)

theorem slice_left (τ : TopologicalSpace Bool) (W : Set (X × Bool))
    (hW : @IsOpen (X × Bool) (@instTopologicalSpaceProd X Bool _ τ) W) (b : Bool) :
    IsOpen {x | (x, b) ∈ W} := by
  letI : TopologicalSpace Bool := τ
  exact hW.preimage (Continuous.prodMk_left b)

theorem vietoris_powerset {U : Set X} (hU : IsOpen U) :
    @IsOpen (Set X) (TopologicalSpace.vietoris X) (powerset U) :=
  isOpen_generateFrom_of_mem (Or.inl ⟨U, hU, rfl⟩)

theorem vietoris_meet {U : Set X} (hU : IsOpen U) :
    @IsOpen (Set X) (TopologicalSpace.vietoris X) {s | (s ∩ U).Nonempty} :=
  isOpen_generateFrom_of_mem (Or.inr ⟨U, hU, rfl⟩)

theorem vietoris_induction (P : Set (Set X) → Prop)
    (hp : ∀ U : Set X, IsOpen U → P (powerset U))
    (hm : ∀ U : Set X, IsOpen U → P {s | (s ∩ U).Nonempty})
    (hu : P univ) (hi : ∀ s t, P s → P t → P (s ∩ t))
    (hs : ∀ K : Set (Set (Set X)), (∀ s ∈ K, P s) → P (⋃₀ K))
    (S : Set (Set X)) (hS : @IsOpen (Set X) (TopologicalSpace.vietoris X) S) : P S := by
  have hS' : GenerateOpen (powerset '' {U : Set X | IsOpen U} ∪
      (fun V => {s : Set X | (s ∩ V).Nonempty}) '' {V : Set X | IsOpen V}) S := hS
  clear hS
  induction hS' with
  | basic s h =>
    rcases h with ⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩
    · exact hp U hU
    · exact hm U hU
  | univ => exact hu
  | inter s t _ _ ihs iht => exact hi s t ihs iht
  | sUnion K _ ih => exact hs K ih

/-! ### Part 1 -/

theorem graph_sandwich (τ : TopologicalSpace Bool) (S : Set (Set X))
    (hS : @IsOpen (Set X) (graphTopology X τ) S) :
    ∀ A ∈ S, ∃ C U : Set X, IsClosed C ∧ IsOpen U ∧ C ⊆ A ∧ A ⊆ U ∧
      ∀ B, C ⊆ B → B ⊆ U → B ∈ S := by
  refine graph_induction τ (fun S => ∀ A ∈ S, ∃ C U : Set X, IsClosed C ∧ IsOpen U ∧ C ⊆ A ∧
      A ⊆ U ∧ ∀ B, C ⊆ B → B ⊆ U → B ∈ S) ?_ ?_ ?_ ?_ S hS
  · intro W hW A hA
    have hA' : (∀ x ∈ A, (x, true) ∈ W) ∧ (∀ x ∉ A, (x, false) ∈ W) := hA
    refine ⟨{x | (x, false) ∈ W}ᶜ, {x | (x, true) ∈ W}, ?_, slice_left τ W hW true, ?_, ?_, ?_⟩
    · exact (slice_left τ W hW false).isClosed_compl
    · intro x hx
      by_contra hxA
      exact hx (hA'.2 x hxA)
    · intro x hx; exact hA'.1 x hx
    · intro B hCB hBU
      refine ⟨fun x hx => hBU hx, fun x hx => ?_⟩
      by_contra h
      exact hx (hCB h)
  · intro A _
    exact ⟨∅, univ, isClosed_empty, isOpen_univ, empty_subset _, subset_univ _,
      fun B _ _ => mem_univ B⟩
  · intro s t hs ht A hA
    obtain ⟨C1, U1, hC1, hU1, h1, h2, h3⟩ := hs A hA.1
    obtain ⟨C2, U2, hC2, hU2, h4, h5, h6⟩ := ht A hA.2
    exact ⟨C1 ∪ C2, U1 ∩ U2, hC1.union hC2, hU1.inter hU2, union_subset h1 h4, subset_inter h2 h5,
      fun B hB hB' => ⟨h3 B (subset_union_left.trans hB) (hB'.trans inter_subset_left),
        h6 B (subset_union_right.trans hB) (hB'.trans inter_subset_right)⟩⟩
  · intro K ih A hA
    obtain ⟨s, hsK, hAs⟩ := hA
    obtain ⟨C, U, hC, hU, h1, h2, h3⟩ := ih s hsK A hAs
    exact ⟨C, U, hC, hU, h1, h2, fun B hB hB' => ⟨s, hsK, h3 B hB hB'⟩⟩

theorem part1 : graphTopology X ⊥ ≤ TopologicalSpace.vietoris X ↔ T1Space X := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    have hS : @IsOpen (Set X) (graphTopology X ⊥) {s : Set X | (s ∩ univ).Nonempty} :=
      h _ (vietoris_meet isOpen_univ)
    obtain ⟨C, U, hC, hU, h1, h2, h3⟩ := graph_sandwich ⊥ _ hS {x} ⟨x, rfl, mem_univ x⟩
    have hCn : (C ∩ univ).Nonempty := h3 C subset_rfl (h1.trans h2)
    have hCx : C = {x} := by
      rcases subset_singleton_iff_eq.1 h1 with h | h
      · rw [h] at hCn
        obtain ⟨y, hy, _⟩ := hCn
        exact absurd hy (notMem_empty y)
      · exact h
    exact hCx ▸ hC
  · intro hT
    refine le_generateFrom ?_
    rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
    · have key : powerset U = graphOpen (Prod.fst ⁻¹' U ∪ Prod.snd ⁻¹' {false}) := by
        ext A
        constructor
        · intro hA
          exact ⟨fun x hx => Or.inl (hA hx), fun x _ => Or.inr rfl⟩
        · intro hA x hx
          have hA' : (∀ x ∈ A, (x, true) ∈ (Prod.fst ⁻¹' U ∪ Prod.snd ⁻¹' {false} : Set (X × Bool))) ∧
            (∀ x ∉ A, (x, false) ∈ (Prod.fst ⁻¹' U ∪ Prod.snd ⁻¹' {false} : Set (X × Bool))) := hA
          rcases hA'.1 x hx with h | h
          · exact h
          · exact absurd h (by simp)
      rw [key]
      apply graphOpen_isOpen
      letI : TopologicalSpace Bool := ⊥
      haveI : DiscreteTopology Bool := ⟨rfl⟩
      exact (hU.preimage continuous_fst).union ((isOpen_discrete _).preimage continuous_snd)
    · have key : {s : Set X | (s ∩ U).Nonempty} =
          ⋃ x ∈ U, graphOpen (Prod.snd ⁻¹' {true} ∪ Prod.fst ⁻¹' {x}ᶜ) := by
        ext A
        simp only [mem_iUnion]
        constructor
        · rintro ⟨x, hxA, hxU⟩
          refine ⟨x, hxU, fun y _ => Or.inl rfl, fun y hy => Or.inr ?_⟩
          intro hyx
          have hyx' : y = x := hyx
          exact hy (hyx' ▸ hxA)
        · rintro ⟨x, hxU, hA⟩
          have hA' : (∀ y ∈ A, (y, true) ∈ (Prod.snd ⁻¹' {true} ∪ Prod.fst ⁻¹' {x}ᶜ : Set (X × Bool))) ∧
            (∀ y ∉ A, (y, false) ∈ (Prod.snd ⁻¹' {true} ∪ Prod.fst ⁻¹' {x}ᶜ : Set (X × Bool))) := hA
          refine ⟨x, ?_, hxU⟩
          by_contra hxA
          rcases hA'.2 x hxA with h | h
          · exact absurd h (by simp)
          · exact h rfl
      show @IsOpen (Set X) (graphTopology X ⊥) {s : Set X | (s ∩ U).Nonempty}
      rw [key]
      letI : TopologicalSpace (Set X) := graphTopology X ⊥
      refine isOpen_biUnion (fun x _ => ?_)
      apply graphOpen_isOpen
      letI : TopologicalSpace Bool := ⊥
      haveI : DiscreteTopology Bool := ⟨rfl⟩
      exact ((isOpen_discrete _).preimage continuous_snd).union
        (isOpen_compl_singleton.preimage continuous_fst)

/-! ### Parts 2 and 4 -/

theorem vietoris_univ_mem (S : Set (Set X))
    (hS : @IsOpen (Set X) (TopologicalSpace.vietoris X) S) :
    univ ∈ S → ∃ F : Set (Set X), F.Finite ∧ (∀ V ∈ F, IsOpen V ∧ V.Nonempty) ∧
      ∀ B : Set X, (∀ V ∈ F, (B ∩ V).Nonempty) → B ∈ S := by
  refine vietoris_induction (fun S => univ ∈ S → ∃ F : Set (Set X), F.Finite ∧
      (∀ V ∈ F, IsOpen V ∧ V.Nonempty) ∧
      ∀ B : Set X, (∀ V ∈ F, (B ∩ V).Nonempty) → B ∈ S) ?_ ?_ ?_ ?_ ?_ S hS
  · intro U _ hU
    exact ⟨∅, finite_empty, fun V hV => absurd hV (notMem_empty V),
      fun B _ => (subset_univ B).trans hU⟩
  · intro U hU hne
    refine ⟨{U}, finite_singleton U, ?_, ?_⟩
    · intro V hV
      have hV' : V = U := hV
      subst hV'
      obtain ⟨y, _, hy⟩ := hne
      exact ⟨hU, y, hy⟩
    · intro B hB; exact hB U rfl
  · intro _
    exact ⟨∅, finite_empty, fun V hV => absurd hV (notMem_empty V), fun B _ => mem_univ B⟩
  · intro s t hs ht h
    obtain ⟨F1, hF1, hF1', h1⟩ := hs h.1
    obtain ⟨F2, hF2, hF2', h2⟩ := ht h.2
    refine ⟨F1 ∪ F2, hF1.union hF2, ?_, fun B hB =>
      ⟨h1 B fun V hV => hB V (Or.inl hV), h2 B fun V hV => hB V (Or.inr hV)⟩⟩
    rintro V (hV | hV)
    · exact hF1' V hV
    · exact hF2' V hV
  · intro K ih h
    obtain ⟨s, hsK, hs⟩ := h
    obtain ⟨F, hF, hF', h1⟩ := ih s hsK hs
    exact ⟨F, hF, hF', fun B hB => ⟨s, hsK, h1 B hB⟩⟩

theorem finite_discrete_of_singleton_univ
    (h : @IsOpen (Set X) (TopologicalSpace.vietoris X) {(univ : Set X)}) :
    Finite X ∧ DiscreteTopology X := by
  obtain ⟨F, hF, hF', hB⟩ := vietoris_univ_mem _ h rfl
  have hB' : ∀ B : Set X, (∀ V ∈ F, (B ∩ V).Nonempty) → B = univ := hB
  have hne : ∀ V ∈ F, ∃ x, x ∈ V := fun V hV => (hF' V hV).2
  choose g hg using hne
  haveI : Finite F := hF.to_subtype
  have hT : range (fun v : F => g v.1 v.2) = univ :=
    hB' _ fun V hV => ⟨g V hV, ⟨⟨V, hV⟩, rfl⟩, hg V hV⟩
  constructor
  · have hfin : (univ : Set X).Finite := hT ▸ finite_range _
    exact finite_univ_iff.1 hfin
  · rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hne : ({x}ᶜ : Set X) ≠ univ := by
      intro h
      have hx : x ∈ ({x}ᶜ : Set X) := h ▸ mem_univ x
      exact hx rfl
    have hex : ¬ ∀ V ∈ F, (({x}ᶜ : Set X) ∩ V).Nonempty := fun h => hne (hB' _ h)
    simp only [not_forall] at hex
    obtain ⟨V, hV, hVe⟩ := hex
    have hsub : V ⊆ {x} := by
      intro y hy
      by_contra hyx
      exact hVe ⟨y, hyx, hy⟩
    rcases subset_singleton_iff_eq.1 hsub with h0 | h1
    · exact absurd h0 (hF' V hV).2.ne_empty
    · exact h1 ▸ (hF' V hV).1

theorem singleton_univ_eq :
    ({univ} : Set (Set X)) = graphOpen (Prod.snd ⁻¹' {true} : Set (X × Bool)) := by
  ext A
  constructor
  · intro hA
    have hA' : A = univ := hA
    subst hA'
    exact ⟨fun x _ => rfl, fun x hx => absurd (mem_univ x) hx⟩
  · intro hA
    have hA' : (∀ x ∈ A, (x, true) ∈ (Prod.snd ⁻¹' {true} : Set (X × Bool))) ∧
      (∀ x ∉ A, (x, false) ∈ (Prod.snd ⁻¹' {true} : Set (X × Bool))) := hA
    show A = univ
    refine eq_univ_of_forall fun x => ?_
    by_contra hx
    exact absurd (hA'.2 x hx) (by simp)

theorem part24_mp (τ : TopologicalSpace Bool) (hτ : @IsOpen Bool τ {true})
    (h : TopologicalSpace.vietoris X ≤ graphTopology X τ) : Finite X ∧ DiscreteTopology X := by
  apply finite_discrete_of_singleton_univ
  apply h
  rw [singleton_univ_eq]
  apply graphOpen_isOpen
  letI : TopologicalSpace Bool := τ
  exact hτ.preimage continuous_snd

theorem vietoris_eq_bot [Finite X] [DiscreteTopology X] : TopologicalSpace.vietoris X = ⊥ := by
  apply eq_bot_of_singletons_open
  intro A
  have key : ({A} : Set (Set X)) = powerset A ∩ ⋂ x ∈ A, {B : Set X | (B ∩ {x}).Nonempty} := by
    ext B
    simp only [mem_singleton_iff, mem_inter_iff, mem_powerset_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨subset_rfl, fun x hx => ⟨x, hx, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      refine subset_antisymm h1 fun x hx => ?_
      obtain ⟨y, hy, hyx⟩ := h2 x hx
      have hyx' : y = x := hyx
      exact hyx' ▸ hy
  rw [key]
  letI : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  exact (vietoris_powerset (isOpen_discrete A)).inter
    ((toFinite A).isOpen_biInter fun x _ => vietoris_meet (isOpen_discrete {x}))

theorem part24_mpr (t : TopologicalSpace (Set X)) (h : Finite X ∧ DiscreteTopology X) :
    TopologicalSpace.vietoris X ≤ t := by
  obtain ⟨h1, h2⟩ := h
  rw [vietoris_eq_bot]
  exact bot_le

/-! ### Parts 3 and 5 -/

theorem graph_empty_univ (τ : TopologicalSpace Bool)
    (hτ : ∀ U : Set Bool, @IsOpen Bool τ U → false ∈ U → true ∈ U)
    (S : Set (Set X)) (hS : @IsOpen (Set X) (graphTopology X τ) S) : ∅ ∈ S → univ ∈ S := by
  refine graph_induction τ (fun S => ∅ ∈ S → univ ∈ S) ?_ ?_ ?_ ?_ S hS
  · intro W hW h0
    have h0' : (∀ x ∈ (∅ : Set X), (x, true) ∈ W) ∧ (∀ x ∉ (∅ : Set X), (x, false) ∈ W) := h0
    refine ⟨fun x _ => ?_, fun x hx => absurd (mem_univ x) hx⟩
    exact hτ _ (slice_right τ W hW x) (h0'.2 x (notMem_empty x))
  · intro _; exact mem_univ _
  · intro s t hs ht h; exact ⟨hs h.1, ht h.2⟩
  · intro K ih h
    obtain ⟨s, hsK, hs⟩ := h
    exact ⟨s, hsK, ih s hsK hs⟩

theorem part35_mp (τ : TopologicalSpace Bool)
    (hτ : ∀ U : Set Bool, @IsOpen Bool τ U → false ∈ U → true ∈ U)
    (h : graphTopology X τ ≤ TopologicalSpace.vietoris X) : IsEmpty X := by
  have h1 : @IsOpen (Set X) (graphTopology X τ) (powerset ∅) :=
    h _ (vietoris_powerset isOpen_empty)
  have h2 : (univ : Set X) ∈ powerset (∅ : Set X) :=
    graph_empty_univ τ hτ _ h1 (empty_subset _)
  exact ⟨fun x => h2 (mem_univ x)⟩

theorem part35_mpr (s t : TopologicalSpace (Set X)) (h : IsEmpty X) : s ≤ t :=
  le_of_eq (Subsingleton.elim _ _)

/-! ### Part 6 -/

theorem part6 : TopologicalSpace.vietoris X ≤ graphTopology X ⊤ := by
  refine le_generateFrom ?_
  rintro _ ⟨W, hW, rfl⟩
  have hsl : ∀ x, {b | (x, b) ∈ W} = (∅ : Set Bool) ∨ {b | (x, b) ∈ W} = (univ : Set Bool) :=
    fun x => (TopologicalSpace.isOpen_top_iff _).1 (slice_right ⊤ W hW x)
  by_cases hall : ∀ x b, (x, b) ∈ W
  · have key : graphOpen W = univ :=
      eq_univ_of_forall fun A => ⟨fun x _ => hall x true, fun x _ => hall x false⟩
    rw [key]; exact @isOpen_univ _ (TopologicalSpace.vietoris X)
  · have key : graphOpen W = ∅ := by
      simp only [not_forall] at hall
      obtain ⟨x, b, hxb⟩ := hall
      have hx : {b | (x, b) ∈ W} = (∅ : Set Bool) := by
        rcases hsl x with h | h
        · exact h
        · exact absurd (h ▸ mem_univ b : b ∈ {b | (x, b) ∈ W}) hxb
      apply eq_empty_of_forall_notMem
      intro A hA
      have hA' : (∀ x ∈ A, (x, true) ∈ W) ∧ (∀ x ∉ A, (x, false) ∈ W) := hA
      by_cases hxA : x ∈ A
      · have hmem : true ∈ {b | (x, b) ∈ W} := hA'.1 x hxA
        rw [hx] at hmem; exact hmem
      · have hmem : false ∈ {b | (x, b) ∈ W} := hA'.2 x hxA
        rw [hx] at hmem; exact hmem
    rw [key]; exact @isOpen_empty _ (TopologicalSpace.vietoris X)

end OMA.Aux443076

theorem OMA.solution : type_of% @OMA.S_mo_443076.main := by
  intro X _
  refine ⟨OMA.Aux443076.part1,
    ⟨OMA.Aux443076.part24_mp ⊥ (isOpen_discrete _), OMA.Aux443076.part24_mpr _⟩,
    ⟨OMA.Aux443076.part35_mp OMA.S_mo_443076.sierpinski (fun U hU hf => hU hf),
      OMA.Aux443076.part35_mpr _ _⟩,
    ⟨OMA.Aux443076.part24_mp OMA.S_mo_443076.sierpinski (fun h => rfl),
      OMA.Aux443076.part24_mpr _⟩,
    ⟨OMA.Aux443076.part35_mp ⊤ ?_, OMA.Aux443076.part35_mpr _ _⟩, OMA.Aux443076.part6⟩
  intro U hU hf
  rcases (TopologicalSpace.isOpen_top_iff U).1 hU with h | h
  · rw [h] at hf; exact absurd hf (Set.notMem_empty _)
  · rw [h]; exact Set.mem_univ _
