import OMAStatements.S_mo_463095

namespace OMA.P_mo_463095

open OMA.S_mo_463095

section OpenEmbedding

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private lemma invGermRel_equiv (f : X → Y) (G : Presheaf Y) (U : OpenSet X) :
    Equivalence (invGermRel f G U) where
  refl a := ⟨a.V, a.hsub, Set.Subset.refl _, Set.Subset.refl _, rfl⟩
  symm := fun ⟨W, hW, h1, h2, hres⟩ => ⟨W, hW, h2, h1, hres.symm⟩
  trans := fun {a b c} ⟨W₁, hW₁, ha1, hb1, hr1⟩ ⟨W₂, hW₂, hb2, hc2, hr2⟩ =>
    ⟨⟨W₁.1 ∩ W₂.1, W₁.2.inter W₂.2⟩,
      Set.subset_inter hW₁ hW₂,
      Set.inter_subset_left.trans ha1,
      Set.inter_subset_right.trans hc2,
      by
        rw [← G.res_comp Set.inter_subset_left ha1 a.sec, hr1,
          G.res_comp Set.inter_subset_left hb1 b.sec,
          ← G.res_comp Set.inter_subset_right hb2 b.sec, hr2,
          G.res_comp Set.inter_subset_right hc2 c.sec]⟩

private lemma openMapColimitEval_bijective (f : X → Y) (G : Presheaf Y)
    (hopen : IsOpenMap f) (U : OpenSet X) :
    Function.Bijective (openMapColimitEval f G hopen U) := by
  let fU : OpenSet Y := ⟨f '' U.1, hopen U.1 U.2⟩
  let inv : G.obj fU → (inverseImagePresheaf f G).obj U :=
    fun x => Quot.mk (invGermRel f G U) ⟨fU, Set.Subset.refl _, x⟩
  have hleft : Function.LeftInverse inv (openMapColimitEval f G hopen U) := by
    intro s
    refine Quot.inductionOn s fun a => ?_
    exact Quot.sound ⟨fU, Set.Subset.refl _, Set.Subset.refl _, a.hsub, G.res_id fU _⟩
  have hright : Function.RightInverse inv (openMapColimitEval f G hopen U) := by
    intro x
    exact G.res_id fU x
  exact ⟨hleft.injective, hright.surjective⟩

private lemma openMapColimitEval_natural (f : X → Y) (G : Presheaf Y)
    (hopen : IsOpenMap f) {U U' : OpenSet X} (h : U'.1 ⊆ U.1)
    (s : (inverseImagePresheaf f G).obj U) :
    openMapColimitEval f G hopen U' ((inverseImagePresheaf f G).res h s) =
      G.res (U := ⟨f '' U.1, hopen U.1 U.2⟩) (V := ⟨f '' U'.1, hopen U'.1 U'.2⟩)
        (Set.image_mono h) (openMapColimitEval f G hopen U s) := by
  refine Quot.inductionOn s fun a => ?_
  exact (G.res_comp (Set.image_mono h) a.hsub a.sec).symm

private lemma openEmbedding_isSheaf (f : X → Y) (G : Presheaf Y)
    (hopen : IsOpenMap f) (hinj : Function.Injective f) (hG : IsSheaf G) :
    IsSheaf (inverseImagePresheaf f G) := by
  intro U ι Us hcov
  let fU : OpenSet Y := ⟨f '' U.1, hopen U.1 U.2⟩
  let fUs : ι → OpenSet Y := fun i => ⟨f '' (Us i).1, hopen (Us i).1 (Us i).2⟩
  have hfcov : fU.1 = ⋃ i, (fUs i).1 := by
    change f '' U.1 = ⋃ i, f '' (Us i).1
    rw [hcov, Set.image_iUnion]
  have hGf := hG fU ι fUs hfcov
  refine ⟨?_, ?_⟩
  · intro s t hst
    apply (openMapColimitEval_bijective f G hopen U).1
    apply hGf.1
    intro i
    have hi := congrArg (openMapColimitEval f G hopen (Us i)) (hst i)
    rw [openMapColimitEval_natural, openMapColimitEval_natural] at hi
    exact hi
  · intro fam hfam
    let gfam : ∀ i, G.obj (fUs i) := fun i => openMapColimitEval f G hopen (Us i) (fam i)
    have hgfam : ∀ i j,
        G.res (U := fUs i) (V := ⟨(fUs i).1 ∩ (fUs j).1, (fUs i).2.inter (fUs j).2⟩)
          Set.inter_subset_left (gfam i) =
        G.res (U := fUs j) (V := ⟨(fUs i).1 ∩ (fUs j).1, (fUs i).2.inter (fUs j).2⟩)
          Set.inter_subset_right (gfam j) := by
      intro i j
      have hij := congrArg
        (openMapColimitEval f G hopen ⟨(Us i).1 ∩ (Us j).1, (Us i).2.inter (Us j).2⟩)
        (hfam i j)
      rw [openMapColimitEval_natural, openMapColimitEval_natural] at hij
      have hset : (⟨f '' ((Us i).1 ∩ (Us j).1), hopen _ ((Us i).2.inter (Us j).2)⟩ : OpenSet Y) =
          ⟨(fUs i).1 ∩ (fUs j).1, (fUs i).2.inter (fUs j).2⟩ := by
        apply Subtype.ext
        exact Set.image_inter hinj
      have hcast :
          ∀ {W₁ W₂ : OpenSet Y} (heq : W₁ = W₂)
            (h1 : W₁.1 ⊆ (fUs i).1) (h2 : W₁.1 ⊆ (fUs j).1)
            (h1' : W₂.1 ⊆ (fUs i).1) (h2' : W₂.1 ⊆ (fUs j).1),
            G.res h1 (gfam i) = G.res h2 (gfam j) →
            G.res h1' (gfam i) = G.res h2' (gfam j) := by
        intro W₁ W₂ heq
        subst heq
        intro _ _ _ _ h
        exact h
      exact hcast hset _ _ _ _ hij
    rcases hGf.2 gfam hgfam with ⟨g, hg⟩
    let s : (inverseImagePresheaf f G).obj U :=
      Quot.mk (invGermRel f G U) ⟨fU, Set.Subset.refl _, g⟩
    refine ⟨s, fun i => ?_⟩
    apply (openMapColimitEval_bijective f G hopen (Us i)).1
    rw [openMapColimitEval_natural]
    have hev : openMapColimitEval f G hopen U s = g := G.res_id fU g
    rw [hev]
    exact hg i

end OpenEmbedding

section IrreducibleConstSheaf

private def irredConstPresheaf (Y : Type) [TopologicalSpace Y] : Presheaf Y where
  obj V := V.1.Nonempty → Bool
  res hVU s hV := s (hV.mono hVU)
  res_id _ _ := rfl
  res_comp _ _ _ := rfl

private lemma irredConstPresheaf_isSheaf (Y : Type) [TopologicalSpace Y]
    (hirred : ∀ U V : OpenSet Y, U.1.Nonempty → V.1.Nonempty → (U.1 ∩ V.1).Nonempty) :
    IsSheaf (irredConstPresheaf Y) := by
  intro U ι Us hcov
  refine ⟨?_, ?_⟩
  · intro s t hst
    funext hU
    rcases hU with ⟨y, hy⟩
    rw [hcov, Set.mem_iUnion] at hy
    rcases hy with ⟨i, hyi⟩
    exact congrFun (hst i) ⟨y, hyi⟩
  · intro fam hfam
    let s : U.1.Nonempty → Bool := fun hU =>
      have hex : ∃ i, (Us i).1.Nonempty := by
        rcases hU with ⟨y, hy⟩
        rw [hcov, Set.mem_iUnion] at hy
        rcases hy with ⟨i, hyi⟩
        exact ⟨i, ⟨y, hyi⟩⟩
      fam (Classical.choose hex) (Classical.choose_spec hex)
    refine ⟨s, fun j => ?_⟩
    funext hUj
    have hU : U.1.Nonempty := hUj.mono (hcov ▸ Set.subset_iUnion (fun k => (Us k).1) j)
    have hex : ∃ i, (Us i).1.Nonempty := ⟨j, hUj⟩
    let i := Classical.choose hex
    have hUi : (Us i).1.Nonempty := Classical.choose_spec hex
    have hinter : ((Us i).1 ∩ (Us j).1).Nonempty := hirred (Us i) (Us j) hUi hUj
    exact congrFun (hfam i j) hinter

private def evalNonemptyGerm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (U : OpenSet X) (hU : (f '' U.1).Nonempty) :
    (inverseImagePresheaf f (irredConstPresheaf Y)).obj U → Bool :=
  Quot.lift
    (fun a => a.sec (hU.mono a.hsub))
    (by
      intro a b ⟨W, hW, h1, h2, hres⟩
      exact congrFun hres (hU.mono hW))

private lemma two_disjoint_not_sheaf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (U₀ U₁ : OpenSet X)
    (hcov : (Set.univ : Set X) = U₀.1 ∪ U₁.1)
    (hdisj : U₀.1 ∩ U₁.1 = ∅)
    (h0 : (f '' U₀.1).Nonempty) (h1 : (f '' U₁.1).Nonempty) :
    ¬ IsSheaf (inverseImagePresheaf f (irredConstPresheaf Y)) := by
  intro hsh
  let G := irredConstPresheaf Y
  let U : OpenSet X := ⟨Set.univ, isOpen_univ⟩
  let Us : Bool → OpenSet X := fun b => if b then U₁ else U₀
  have hUcov : U.1 = ⋃ b : Bool, (Us b).1 := by
    change Set.univ = ⋃ b : Bool, (Us b).1
    rw [hcov]
    ext x
    simp [Us]
  let Vuniv : OpenSet Y := ⟨Set.univ, isOpen_univ⟩
  let fam : ∀ b : Bool, (inverseImagePresheaf f G).obj (Us b) :=
    fun b => Quot.mk (invGermRel f G (Us b)) ⟨Vuniv, Set.subset_univ _, fun _ => b⟩
  have hcompat : ∀ i j : Bool,
      (inverseImagePresheaf f G).res
        (U := Us i) (V := ⟨(Us i).1 ∩ (Us j).1, (Us i).2.inter (Us j).2⟩)
        Set.inter_subset_left (fam i) =
      (inverseImagePresheaf f G).res
        (U := Us j) (V := ⟨(Us i).1 ∩ (Us j).1, (Us i).2.inter (Us j).2⟩)
        Set.inter_subset_right (fam j) := by
    intro i j
    cases i <;> cases j
    · rfl
    · apply Quot.sound
      refine ⟨⟨∅, isOpen_empty⟩, ?_, Set.empty_subset _, Set.empty_subset _, ?_⟩
      · change f '' (U₀.1 ∩ U₁.1) ⊆ ∅
        rw [hdisj, Set.image_empty]
      · funext hne
        exact (Set.not_nonempty_empty hne).elim
    · apply Quot.sound
      refine ⟨⟨∅, isOpen_empty⟩, ?_, Set.empty_subset _, Set.empty_subset _, ?_⟩
      · change f '' (U₁.1 ∩ U₀.1) ⊆ ∅
        rw [Set.inter_comm, hdisj, Set.image_empty]
      · funext hne
        exact (Set.not_nonempty_empty hne).elim
    · rfl
  rcases (hsh U Bool Us hUcov).2 fam hcompat with ⟨s, hs⟩
  refine Quot.inductionOn s (fun a ha => ?_) hs
  have hfalse : a.sec (h0.mono ((Set.image_mono (Set.subset_univ U₀.1)).trans a.hsub)) = false := by
    have := congrArg (evalNonemptyGerm f U₀ h0) (ha false)
    exact this
  have htrue : a.sec (h1.mono ((Set.image_mono (Set.subset_univ U₁.1)).trans a.hsub)) = true := by
    have := congrArg (evalNonemptyGerm f U₁ h1) (ha true)
    exact this
  have heq : false = true := hfalse.symm.trans htrue
  exact Bool.false_ne_true heq

private lemma open_map_counterexample [TopologicalSpace Bool] [TopologicalSpace Unit]
    (hBool : ∀ s : Set Bool, IsOpen s) (hUnit : ∀ s : Set Unit, IsOpen s) :
    let f : Bool → Unit := fun _ => ()
    Continuous f ∧ IsOpenMap f ∧
      ∃ G : Presheaf Unit, IsSheaf G ∧ ¬ IsSheaf (inverseImagePresheaf f G) := by
  intro f
  refine ⟨continuous_def.mpr (fun _ _ => hBool _), fun _ _ => hUnit _,
    irredConstPresheaf Unit, ?_, ?_⟩
  · apply irredConstPresheaf_isSheaf
    intro U V ⟨u, hu⟩ ⟨v, hv⟩
    cases u; cases v
    exact ⟨(), hu, hv⟩
  · refine two_disjoint_not_sheaf f
      ⟨{false}, hBool _⟩ ⟨{true}, hBool _⟩ ?_ ?_ ⟨(), false, rfl, rfl⟩ ⟨(), true, rfl, rfl⟩
    · ext b
      cases b <;> simp
    · ext b
      cases b <;> simp

private lemma closed_immersion_counterexample :
    ∃ (t : TopologicalSpace (Fin 3)),
      (∀ s : Set (Fin 3), @IsOpen _ t s ↔ s = ∅ ∨ (0 : Fin 3) ∈ s) ∧
      @IsClosed _ t {x : Fin 3 | x ≠ 0} ∧
      letI : TopologicalSpace (Fin 3) := t
      ∃ G : Presheaf (Fin 3), IsSheaf G ∧
        ¬ IsSheaf (inverseImagePresheaf (Subtype.val : {x : Fin 3 // x ≠ 0} → Fin 3) G) := by
  let t : TopologicalSpace (Fin 3) :=
    { IsOpen := fun s => s = ∅ ∨ (0 : Fin 3) ∈ s
      isOpen_univ := Or.inr (Set.mem_univ 0)
      isOpen_inter := fun s u hs hu => by
        rcases hs with rfl | hs0
        · exact Or.inl (Set.empty_inter u)
        · rcases hu with rfl | hu0
          · exact Or.inl (Set.inter_empty s)
          · exact Or.inr ⟨hs0, hu0⟩
      isOpen_sUnion := fun S hS => by
        by_cases h0 : ∃ u ∈ S, (0 : Fin 3) ∈ u
        · rcases h0 with ⟨u, huS, hu0⟩
          exact Or.inr ⟨u, huS, hu0⟩
        · left
          ext x
          simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro u huS hxu
          rcases hS u huS with rfl | hu0
          · exact hxu
          · exact h0 ⟨u, huS, hu0⟩ }
  refine ⟨t, fun _ => Iff.rfl, ?_, ?_⟩
  · refine ⟨Or.inr ?_⟩
    simp
  · let : TopologicalSpace (Fin 3) := t
    refine ⟨irredConstPresheaf (Fin 3), ?_, ?_⟩
    · apply irredConstPresheaf_isSheaf
      intro U V hU hV
      have hU0 : (0 : Fin 3) ∈ U.1 := U.2.resolve_left (Set.nonempty_iff_ne_empty.mp hU)
      have hV0 : (0 : Fin 3) ∈ V.1 := V.2.resolve_left (Set.nonempty_iff_ne_empty.mp hV)
      exact ⟨0, hU0, hV0⟩
    · let p₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
      let p₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
      have hne0 : ∀ x : Fin 3, x ≠ 0 → x = 1 ∨ x = 2 := by
        intro ⟨n, hn⟩ hx
        match n, hn with
        | 0, _ => exact (hx rfl).elim
        | 1, _ => exact Or.inl rfl
        | 2, _ => exact Or.inr rfl
        | n + 3, h => exact absurd h (by omega)
      have hopen1 : IsOpen ({p₁} : Set {x : Fin 3 // x ≠ 0}) := by
        refine ⟨{0, 1}, Or.inr (Or.inl rfl), ?_⟩
        ext ⟨x, hx⟩
        rcases hne0 x hx with rfl | rfl <;> simp [p₁]
      have hopen2 : IsOpen ({p₂} : Set {x : Fin 3 // x ≠ 0}) := by
        refine ⟨{0, 2}, Or.inr (Or.inl rfl), ?_⟩
        ext ⟨x, hx⟩
        rcases hne0 x hx with rfl | rfl <;> simp [p₂]
      refine two_disjoint_not_sheaf (Subtype.val : {x : Fin 3 // x ≠ 0} → Fin 3)
        ⟨{p₁}, hopen1⟩ ⟨{p₂}, hopen2⟩ ?_ ?_ ⟨1, p₁, rfl, rfl⟩ ⟨2, p₂, rfl, rfl⟩
      · ext ⟨x, hx⟩
        rcases hne0 x hx with rfl | rfl <;> simp [p₁, p₂]
      · ext ⟨x, hx⟩
        rcases hne0 x hx with rfl | rfl <;> simp [p₁, p₂]

end IrreducibleConstSheaf

section GodementGluing

private lemma godement_binary_gluing {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (G : Presheaf Y) (U₁ U₂ : OpenSet X) (hG : IsSheaf G)
    (hsep : ∀ (W : OpenSet Y), f '' (U₁.1 ∩ U₂.1) ⊆ W.1 →
      ∃ (V₁ V₂ : OpenSet Y), f '' U₁.1 ⊆ V₁.1 ∧ f '' U₂.1 ⊆ V₂.1 ∧ V₁.1 ∩ V₂.1 ⊆ W.1)
    (s₁ : (inverseImagePresheaf f G).obj U₁) (s₂ : (inverseImagePresheaf f G).obj U₂)
    (hcompat :
      (inverseImagePresheaf f G).res (V := ⟨U₁.1 ∩ U₂.1, U₁.2.inter U₂.2⟩)
        Set.inter_subset_left s₁ =
      (inverseImagePresheaf f G).res (V := ⟨U₁.1 ∩ U₂.1, U₁.2.inter U₂.2⟩)
        Set.inter_subset_right s₂) :
    ∃ s : (inverseImagePresheaf f G).obj ⟨U₁.1 ∪ U₂.1, U₁.2.union U₂.2⟩,
      (inverseImagePresheaf f G).res Set.subset_union_left s = s₁ ∧
      (inverseImagePresheaf f G).res Set.subset_union_right s = s₂ := by
  refine Quot.inductionOn s₁ (fun a₁ => Quot.inductionOn s₂ (fun a₂ hc => ?_)) hcompat
  have hrel : invGermRel f G ⟨U₁.1 ∩ U₂.1, U₁.2.inter U₂.2⟩
      ⟨a₁.V, (Set.image_mono Set.inter_subset_left).trans a₁.hsub, a₁.sec⟩
      ⟨a₂.V, (Set.image_mono Set.inter_subset_right).trans a₂.hsub, a₂.sec⟩ := by
    have heqv := invGermRel_equiv f G ⟨U₁.1 ∩ U₂.1, U₁.2.inter U₂.2⟩
    exact Quotient.exact (s := ⟨_, heqv⟩) hc
  rcases hrel with ⟨W, hW, hWa1, hWa2, hresW⟩
  rcases hsep W hW with ⟨V₁, V₂, hU1V1, hU2V2, hV12W⟩
  let V₁' : OpenSet Y := ⟨V₁.1 ∩ a₁.V.1, V₁.2.inter a₁.V.2⟩
  let V₂' : OpenSet Y := ⟨V₂.1 ∩ a₂.V.1, V₂.2.inter a₂.V.2⟩
  let V : OpenSet Y := ⟨V₁'.1 ∪ V₂'.1, V₁'.2.union V₂'.2⟩
  let Vs : Bool → OpenSet Y := fun b => if b then V₂' else V₁'
  have hVcov : V.1 = ⋃ b : Bool, (Vs b).1 := by
    ext y
    simp [V, Vs]
  let t₁ : G.obj V₁' := G.res Set.inter_subset_right a₁.sec
  let t₂ : G.obj V₂' := G.res Set.inter_subset_right a₂.sec
  let fam : ∀ b : Bool, G.obj (Vs b) := fun b => match b with
    | false => t₁
    | true => t₂
  have hV12'W : V₁'.1 ∩ V₂'.1 ⊆ W.1 :=
    (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left).trans hV12W
  have hagree :
      G.res (U := V₁') (V := ⟨V₁'.1 ∩ V₂'.1, V₁'.2.inter V₂'.2⟩) Set.inter_subset_left t₁ =
      G.res (U := V₂') (V := ⟨V₁'.1 ∩ V₂'.1, V₁'.2.inter V₂'.2⟩) Set.inter_subset_right t₂ := by
    change G.res Set.inter_subset_left (G.res Set.inter_subset_right a₁.sec) =
      G.res Set.inter_subset_right (G.res Set.inter_subset_right a₂.sec)
    rw [G.res_comp, G.res_comp, ← G.res_comp hV12'W hWa1 a₁.sec, hresW, G.res_comp]
  have hfam : ∀ i j : Bool,
      G.res (U := Vs i) (V := ⟨(Vs i).1 ∩ (Vs j).1, (Vs i).2.inter (Vs j).2⟩)
        Set.inter_subset_left (fam i) =
      G.res (U := Vs j) (V := ⟨(Vs i).1 ∩ (Vs j).1, (Vs i).2.inter (Vs j).2⟩)
        Set.inter_subset_right (fam j) := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact hagree
    · have hcomm : (⟨V₂'.1 ∩ V₁'.1, V₂'.2.inter V₁'.2⟩ : OpenSet Y) =
          ⟨V₁'.1 ∩ V₂'.1, V₁'.2.inter V₂'.2⟩ := Subtype.ext (Set.inter_comm _ _)
      have hcast : ∀ {W₁ W₂ : OpenSet Y} (heq : W₁ = W₂)
          (h1 : W₁.1 ⊆ V₂'.1) (h2 : W₁.1 ⊆ V₁'.1)
          (h1' : W₂.1 ⊆ V₂'.1) (h2' : W₂.1 ⊆ V₁'.1),
          G.res h1' t₂ = G.res h2' t₁ → G.res h1 t₂ = G.res h2 t₁ := by
        intro W₁ W₂ heq
        subst heq
        intro _ _ _ _ h
        exact h
      exact hcast hcomm _ _ _ _ hagree.symm
    · rfl
  rcases (hG V Bool Vs hVcov).2 fam hfam with ⟨t, ht⟩
  have hU12V : f '' (U₁.1 ∪ U₂.1) ⊆ V.1 := by
    rw [Set.image_union]
    exact Set.union_subset_union (Set.subset_inter hU1V1 a₁.hsub) (Set.subset_inter hU2V2 a₂.hsub)
  refine ⟨Quot.mk (invGermRel f G ⟨U₁.1 ∪ U₂.1, U₁.2.union U₂.2⟩) ⟨V, hU12V, t⟩, ?_, ?_⟩
  · apply Quot.sound
    refine ⟨V₁', Set.subset_inter hU1V1 a₁.hsub, Set.subset_union_left, Set.inter_subset_right, ?_⟩
    exact ht false
  · apply Quot.sound
    refine ⟨V₂', Set.subset_inter hU2V2 a₂.hsub, Set.subset_union_right, Set.inter_subset_right, ?_⟩
    exact ht true

end GodementGluing

end OMA.P_mo_463095

theorem OMA.solution : type_of% @OMA.S_mo_463095.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y _ _ f G _ hopen hinj hG
    exact ⟨OMA.P_mo_463095.openMapColimitEval_bijective f G hopen,
           OMA.P_mo_463095.openEmbedding_isSheaf f G hopen hinj hG⟩
  · exact fun {_ _} => OMA.P_mo_463095.open_map_counterexample
  · exact OMA.P_mo_463095.closed_immersion_counterexample
  · exact fun {_ _ _ _} => OMA.P_mo_463095.godement_binary_gluing
