import OMAStatements.S_mo_443076

namespace OMA.X_mo_443076

open OMA.S_mo_443076 TopologicalSpace Set
open scoped Topology

universe u
variable {X : Type u} [TopologicalSpace X]

/-- The product topology on `X × Bool` for a chosen topology on `Bool`. -/
abbrev prodTop (X : Type u) [TopologicalSpace X] (τ : TopologicalSpace Bool) :
    TopologicalSpace (X × Bool) :=
  @instTopologicalSpaceProd X Bool _ τ

theorem gT_eq (τ : TopologicalSpace Bool) :
    graphTopology X τ = generateFrom (graphOpen '' {W : Set (X × Bool) | IsOpen[prodTop X τ] W}) :=
  rfl

theorem gen_open (τ : TopologicalSpace Bool) (W : Set (X × Bool)) (hW : IsOpen[prodTop X τ] W) :
    IsOpen[graphTopology X τ] (graphOpen W) := by
  rw [gT_eq]
  exact isOpen_generateFrom_of_mem ⟨W, hW, rfl⟩

theorem hslice (τ : TopologicalSpace Bool) (W : Set (X × Bool)) (hW : IsOpen[prodTop X τ] W)
    (b : Bool) : IsOpen {x : X | (x, b) ∈ W} := by
  let _ := τ
  have hc : Continuous (fun x : X => (x, b)) := by fun_prop
  exact hW.preimage hc

theorem vslice (τ : TopologicalSpace Bool) (W : Set (X × Bool)) (hW : IsOpen[prodTop X τ] W)
    (x : X) : IsOpen[τ] {b : Bool | (x, b) ∈ W} := by
  let _ := τ
  have hc : Continuous (fun b : Bool => (x, b)) := by fun_prop
  exact hW.preimage hc

theorem open_fst (τ : TopologicalSpace Bool) (U : Set X) (hU : IsOpen U) :
    IsOpen[prodTop X τ] {p : X × Bool | p.1 ∈ U} := by
  let _ := τ
  exact hU.preimage continuous_fst

theorem open_snd (τ : TopologicalSpace Bool) (V : Set Bool) (hV : IsOpen[τ] V) :
    IsOpen[prodTop X τ] {p : X × Bool | p.2 ∈ V} := by
  let _ := τ
  exact hV.preimage continuous_snd

/-- Every open set of a graph topology is a union of order intervals with closed bottom and
open top. -/
theorem interval (τ : TopologicalSpace Bool) (S : Set (Set X))
    (hS : IsOpen[graphTopology X τ] S) :
    ∀ A ∈ S, ∃ C U : Set X, IsClosed C ∧ IsOpen U ∧ C ⊆ A ∧ A ⊆ U ∧
      ∀ B : Set X, C ⊆ B → B ⊆ U → B ∈ S := by
  rw [gT_eq] at hS
  change GenerateOpen _ S at hS
  induction hS with
  | basic s hs =>
    obtain ⟨W, hW, rfl⟩ := hs
    intro A hA
    refine ⟨{x | (x, false) ∈ W}ᶜ, {x | (x, true) ∈ W}, ?_, hslice τ W hW true, ?_, ?_, ?_⟩
    · exact (hslice τ W hW false).isClosed_compl
    · intro x hx
      by_contra hxA
      exact hx (hA.2 x hxA)
    · intro x hx
      exact hA.1 x hx
    · intro B hCB hBU
      refine ⟨fun x hx => hBU hx, fun x hx => ?_⟩
      by_contra hxW
      exact hx (hCB hxW)
  | univ =>
    intro A _
    exact ⟨∅, univ, isClosed_empty, isOpen_univ, empty_subset _, subset_univ _, fun _ _ _ => trivial⟩
  | inter s t _ _ ihs iht =>
    intro A hA
    obtain ⟨C1, U1, hC1, hU1, h1, h2, h3⟩ := ihs A hA.1
    obtain ⟨C2, U2, hC2, hU2, k1, k2, k3⟩ := iht A hA.2
    refine ⟨C1 ∪ C2, U1 ∩ U2, hC1.union hC2, hU1.inter hU2, union_subset h1 k1,
      subset_inter h2 k2, fun B hB1 hB2 => ⟨h3 B ?_ ?_, k3 B ?_ ?_⟩⟩
    · exact subset_union_left.trans hB1
    · exact hB2.trans inter_subset_left
    · exact subset_union_right.trans hB1
    · exact hB2.trans inter_subset_right
  | sUnion 𝒮 _ ih =>
    intro A hA
    obtain ⟨s, hs, hAs⟩ := hA
    obtain ⟨C, U, hC, hU, h1, h2, h3⟩ := ih s hs A hAs
    exact ⟨C, U, hC, hU, h1, h2, fun B hB1 hB2 => ⟨s, hs, h3 B hB1 hB2⟩⟩

/-- If every open set of `τ` containing `false` contains `true`, the open sets of the graph
topology are closed under passing to supersets. -/
theorem upward (τ : TopologicalSpace Bool)
    (hτ : ∀ V : Set Bool, IsOpen[τ] V → false ∈ V → true ∈ V) (S : Set (Set X))
    (hS : IsOpen[graphTopology X τ] S) :
    ∀ A ∈ S, ∀ B : Set X, A ⊆ B → B ∈ S := by
  rw [gT_eq] at hS
  change GenerateOpen _ S at hS
  induction hS with
  | basic s hs =>
    obtain ⟨W, hW, rfl⟩ := hs
    intro A hA B hAB
    refine ⟨fun x _ => ?_, fun x hx => hA.2 x (fun h => hx (hAB h))⟩
    by_cases hxA : x ∈ A
    · exact hA.1 x hxA
    · exact hτ _ (vslice τ W hW x) (hA.2 x hxA)
  | univ => intro A _ B _; trivial
  | inter s t _ _ ihs iht =>
    intro A hA B hAB
    exact ⟨ihs A hA.1 B hAB, iht A hA.2 B hAB⟩
  | sUnion 𝒮 _ ih =>
    intro A hA B hAB
    obtain ⟨s, hs, hAs⟩ := hA
    exact ⟨s, hs, ih s hs A hAs B hAB⟩

theorem singleton_univ_open (τ : TopologicalSpace Bool) (h : IsOpen[τ] {true}) :
    IsOpen[graphTopology X τ] {(univ : Set X)} := by
  have hW : IsOpen[prodTop X τ] {p : X × Bool | p.2 ∈ ({true} : Set Bool)} := open_snd τ _ h
  have e : ({(univ : Set X)} : Set (Set X)) =
      graphOpen {p : X × Bool | p.2 ∈ ({true} : Set Bool)} := by
    ext A
    simp only [mem_singleton_iff, graphOpen, mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨fun _ _ => trivial, fun x hx => absurd (mem_univ x) hx⟩
    · rintro ⟨_, h2⟩
      refine eq_univ_of_forall fun x => ?_
      by_contra hx
      exact Bool.false_ne_true (h2 x hx)
  rw [e]
  exact gen_open τ _ hW

/-- If the singleton of the whole space is Vietoris open, the space is finite and discrete. -/
theorem fin_disc_of_open (h : IsOpen[TopologicalSpace.vietoris X] {(univ : Set X)}) :
    Finite X ∧ DiscreteTopology X := by
  obtain ⟨v, ⟨u, ⟨hufin, huopen⟩, rfl⟩, hmem, hsub⟩ :=
    @IsTopologicalBasis.exists_subset_of_mem_open (Set X) (TopologicalSpace.vietoris X) _
      (TopologicalSpace.vietoris.isTopologicalBasis (α := X)) univ {univ} (mem_singleton _) h
  obtain ⟨hcov, hne⟩ := hmem
  constructor
  · rcases isEmpty_or_nonempty X with hE | hN
    · exact Finite.of_subsingleton
    choose! f hf using hne
    have hB : f '' u ∈ {s : Set X | s ⊆ ⋃₀ u ∧ ∀ U ∈ u, (s ∩ U).Nonempty} :=
      ⟨(subset_univ _).trans hcov, fun U hU => ⟨f U, mem_image_of_mem f hU, (hf U hU).2⟩⟩
    have hB' : f '' u = univ := hsub hB
    exact Set.finite_univ_iff.mp (hB' ▸ hufin.image f)
  · rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hnot : ({x}ᶜ : Set X) ∉ {s : Set X | s ⊆ ⋃₀ u ∧ ∀ U ∈ u, (s ∩ U).Nonempty} := by
      intro hB
      have : ({x}ᶜ : Set X) = univ := hsub hB
      have hx : x ∈ ({x}ᶜ : Set X) := this ▸ mem_univ x
      exact hx rfl
    have : ∃ U ∈ u, ¬ (({x}ᶜ : Set X) ∩ U).Nonempty := by
      by_contra hcon
      push Not at hcon
      exact hnot ⟨(subset_univ _).trans hcov, hcon⟩
    obtain ⟨U, hU, hUx⟩ := this
    have hUsub : U ⊆ {x} := by
      intro y hy
      by_contra hyx
      exact hUx ⟨y, hyx, hy⟩
    obtain ⟨y, _, hy⟩ := hne U hU
    have : U = {x} := (Set.Nonempty.subset_singleton_iff ⟨y, hy⟩).mp hUsub
    exact this ▸ huopen U hU

/-- On a finite discrete space the Vietoris topology is finer than every graph topology. -/
theorem fin_disc (τ : TopologicalSpace Bool) [Finite X] [DiscreteTopology X] :
    TopologicalSpace.vietoris X ≤ graphTopology X τ := by
  rw [gT_eq]
  refine le_generateFrom ?_
  rintro _ ⟨W, -, rfl⟩
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  have e : graphOpen W = {A : Set X | A ⊆ {x | (x, true) ∈ W}} ∩
      ⋂ x ∈ {x : X | (x, false) ∉ W}, {A : Set X | (A ∩ {x}).Nonempty} := by
    ext A
    simp only [graphOpen, mem_ofPred_eq, mem_inter_iff, mem_iInter, inter_singleton_nonempty]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => h1 x hx, fun x hx => ?_⟩
      by_contra hxA
      exact hx (h2 x hxA)
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => h1 hx, fun x hx => ?_⟩
      by_contra hxW
      exact hx (h2 x hxW)
  rw [e]
  refine IsOpen.inter ?_ ?_
  · exact (isOpen_discrete _).powerset_vietoris
  · exact (Set.toFinite _).isOpen_biInter fun x _ =>
      TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (isOpen_discrete _)

omit [TopologicalSpace X] in
theorem le_of_isEmpty [IsEmpty X] (t1 t2 : TopologicalSpace (Set X)) : t1 ≤ t2 := by
  intro s _
  rcases s.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
  · exact @isOpen_empty _ t1
  · have : s = univ := by
      refine eq_univ_of_forall fun B => ?_
      have : B = A := by
        ext x
        exact isEmptyElim x
      rwa [this]
    rw [this]
    exact @isOpen_univ _ t1

theorem isEmpty_of_le (τ : TopologicalSpace Bool)
    (hτ : ∀ V : Set Bool, IsOpen[τ] V → false ∈ V → true ∈ V)
    (h : graphTopology X τ ≤ TopologicalSpace.vietoris X) : IsEmpty X := by
  have h1 : IsOpen[TopologicalSpace.vietoris X] (𝒫 (∅ : Set X)) :=
    @IsOpen.powerset_vietoris X _ ∅ isOpen_empty
  have h2 : IsOpen[graphTopology X τ] (𝒫 (∅ : Set X)) := h _ h1
  have h3 := upward τ hτ _ h2 ∅ (by simp) univ (empty_subset _)
  have h4 : (univ : Set X) ⊆ ∅ := h3
  exact ⟨fun x => h4 (mem_univ x)⟩

theorem open_union (τ : TopologicalSpace Bool) (W1 W2 : Set (X × Bool))
    (h1 : IsOpen[prodTop X τ] W1) (h2 : IsOpen[prodTop X τ] W2) :
    IsOpen[prodTop X τ] (W1 ∪ W2) := by
  let _ := τ
  exact h1.union h2

theorem open_bot (V : Set Bool) : IsOpen[(⊥ : TopologicalSpace Bool)] V :=
  @isOpen_discrete Bool ⊥ ⟨rfl⟩ V

theorem top_all (W : Set (X × Bool)) (hW : IsOpen[prodTop X ⊤] W) (x : X) (b b' : Bool)
    (h : (x, b) ∈ W) : (x, b') ∈ W := by
  have hs := vslice ⊤ W hW x
  rcases (TopologicalSpace.isOpen_top_iff _).mp hs with h0 | h1
  · have : b ∈ ({b : Bool | (x, b) ∈ W}) := h
    rw [h0] at this
    exact this.elim
  · have : b' ∈ ({b : Bool | (x, b) ∈ W}) := by rw [h1]; trivial
    exact this

theorem part1_mp (h : graphTopology X ⊥ ≤ TopologicalSpace.vietoris X) : T1Space X := by
  refine ⟨fun x => ?_⟩
  have h1 : IsOpen[TopologicalSpace.vietoris X] {s : Set X | (s ∩ univ).Nonempty} :=
    @TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen X _ univ isOpen_univ
  obtain ⟨C, U, hC, hU, hCA, hAU, hall⟩ :=
    interval ⊥ _ (h _ h1) {x} ⟨x, mem_singleton x, mem_univ x⟩
  have hCne : (C ∩ univ).Nonempty := hall C subset_rfl (hCA.trans hAU)
  have hCx : C = {x} := (Set.Nonempty.subset_singleton_iff (hCne.mono inter_subset_left)).mp hCA
  rw [← hCx]
  exact hC

theorem part1_mpr [T1Space X] : graphTopology X ⊥ ≤ TopologicalSpace.vietoris X := by
  unfold TopologicalSpace.vietoris
  refine le_generateFrom ?_
  rintro s (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩)
  · have e : 𝒫 U = graphOpen ({p : X × Bool | p.2 ∈ ({false} : Set Bool)} ∪ {p | p.1 ∈ U}) := by
      ext A
      constructor
      · intro hA
        exact ⟨fun x hx => Or.inr (hA hx), fun x _ => Or.inl rfl⟩
      · rintro ⟨h1, _⟩ x hx
        rcases h1 x hx with h | h
        · have h' : true = false := h
          exact absurd h' (by decide)
        · exact h
    rw [e]
    exact gen_open ⊥ _ (open_union ⊥ _ _ (open_snd ⊥ _ (open_bot _)) (open_fst ⊥ U hU))
  · have e : {s : Set X | (s ∩ V).Nonempty} =
        ⋃₀ {T : Set (Set X) | ∃ x ∈ V, T = graphOpen
          ({p : X × Bool | p.2 ∈ ({true} : Set Bool)} ∪ {p | p.1 ∈ ({x}ᶜ : Set X)})} := by
      ext A
      constructor
      · rintro ⟨x, hxA, hxV⟩
        refine ⟨_, ⟨x, hxV, rfl⟩, fun a _ => Or.inl rfl, fun a ha => Or.inr ?_⟩
        intro hax
        have hax' : a = x := hax
        exact ha (hax' ▸ hxA)
      · rintro ⟨T, ⟨x, hxV, rfl⟩, _, h2⟩
        refine ⟨x, ?_, hxV⟩
        by_contra hxA
        rcases h2 x hxA with h | h
        · have h' : false = true := h
          exact absurd h' (by decide)
        · exact h rfl
    show IsOpen[graphTopology X ⊥] {s : Set X | (s ∩ V).Nonempty}
    rw [e, gT_eq]
    refine GenerateOpen.sUnion _ (fun T hT => ?_)
    obtain ⟨x, _, rfl⟩ := hT
    exact GenerateOpen.basic _ ⟨_, open_union ⊥ _ _ (open_snd ⊥ _ (open_bot _))
      (open_fst ⊥ _ isOpen_compl_singleton), rfl⟩

theorem part6 : TopologicalSpace.vietoris X ≤ graphTopology X ⊤ := by
  rw [gT_eq]
  refine le_generateFrom ?_
  rintro _ ⟨W, hW, rfl⟩
  rcases (graphOpen W).eq_empty_or_nonempty with h | ⟨A, hA⟩
  · rw [h]
    exact @isOpen_empty _ (TopologicalSpace.vietoris X)
  · have : graphOpen W = univ := by
      refine eq_univ_of_forall fun B => ?_
      have key : ∀ x : X, ∀ b : Bool, (x, b) ∈ W := by
        intro x b
        by_cases hx : x ∈ A
        · exact top_all W hW x true b (hA.1 x hx)
        · exact top_all W hW x false b (hA.2 x hx)
      exact ⟨fun x _ => key x true, fun x _ => key x false⟩
    rw [this]
    exact @isOpen_univ _ (TopologicalSpace.vietoris X)

end OMA.X_mo_443076

open OMA.S_mo_443076 OMA.X_mo_443076 in
theorem OMA.solution : type_of% @OMA.S_mo_443076.main := by
  intro X _
  refine ⟨⟨part1_mp, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, part6⟩
  · exact part1_mpr
  · exact fin_disc_of_open (h _ (singleton_univ_open ⊥ (open_bot _)))
  · obtain ⟨_, _⟩ := h
    exact fin_disc ⊥
  · exact isEmpty_of_le sierpinski (fun V hV => hV) h
  · exact le_of_isEmpty _ _
  · exact fin_disc_of_open (h _ (singleton_univ_open sierpinski (fun _ => Set.mem_singleton true)))
  · obtain ⟨_, _⟩ := h
    exact fin_disc sierpinski
  · refine isEmpty_of_le ⊤ (fun V hV hf => ?_) h
    rcases (TopologicalSpace.isOpen_top_iff _).mp hV with rfl | rfl
    · exact hf.elim
    · trivial
  · exact le_of_isEmpty _ _
