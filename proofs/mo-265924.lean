import OMAStatements.S_mo_265924

namespace OMA.S_mo_265924

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

private abbrev C0 := Finset (Fin 3)

private inductive D0 : Type
  | prin (s : C0)
  | e1
  | e2
  deriving DecidableEq

private def toDown : D0 → Finset C0
  | D0.prin s => s.powerset
  | D0.e1 => {∅, {0}, {2}}
  | D0.e2 => Finset.univ.erase Finset.univ

private theorem toDown_injective : Function.Injective toDown := by
  intro a b h
  cases a with
  | prin s =>
    cases b with
    | prin t =>
      congr 1
      have hs : s ∈ t.powerset := by
        change s ∈ toDown (D0.prin t)
        rw [← h]
        exact Finset.mem_powerset.mpr le_rfl
      have ht : t ∈ s.powerset := by
        change t ∈ toDown (D0.prin s)
        rw [h]
        exact Finset.mem_powerset.mpr le_rfl
      exact le_antisymm (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp ht)
    | e1 =>
      exfalso
      have hcard := congrArg Finset.card h
      simp only [toDown, Finset.card_powerset] at hcard
      have hc : s.card ≤ 3 := by simpa using Finset.card_le_univ s
      have h3 : (({∅, {0}, {2}} : Finset C0)).card = 3 := by decide
      rw [h3] at hcard
      interval_cases s.card <;> contradiction
    | e2 =>
      exfalso
      have hcard := congrArg Finset.card h
      simp only [toDown, Finset.card_powerset] at hcard
      have hc : s.card ≤ 3 := by simpa using Finset.card_le_univ s
      have h7 : ((Finset.univ.erase Finset.univ : Finset C0)).card = 7 := by decide
      rw [h7] at hcard
      interval_cases s.card <;> contradiction
  | e1 =>
    cases b with
    | prin t =>
      exfalso
      have hcard := congrArg Finset.card h
      simp only [toDown, Finset.card_powerset] at hcard
      have hc : t.card ≤ 3 := by simpa using Finset.card_le_univ t
      have h3 : (({∅, {0}, {2}} : Finset C0)).card = 3 := by decide
      rw [h3] at hcard
      interval_cases t.card <;> contradiction
    | e1 => rfl
    | e2 =>
      exfalso
      have hcard := congrArg Finset.card h
      have hne : (({∅, {0}, {2}} : Finset C0)).card ≠
          ((Finset.univ.erase Finset.univ : Finset C0)).card := by decide
      exact hne hcard
  | e2 =>
    cases b with
    | prin t =>
      exfalso
      have hcard := congrArg Finset.card h
      simp only [toDown, Finset.card_powerset] at hcard
      have hc : t.card ≤ 3 := by simpa using Finset.card_le_univ t
      have h7 : ((Finset.univ.erase Finset.univ : Finset C0)).card = 7 := by decide
      rw [h7] at hcard
      interval_cases t.card <;> contradiction
    | e1 =>
      exfalso
      have hcard := congrArg Finset.card h
      have hne : ((Finset.univ.erase Finset.univ : Finset C0)).card ≠
          (({∅, {0}, {2}} : Finset C0)).card := by decide
      exact hne hcard
    | e2 => rfl

private def d0Equiv : D0 ≃ C0 ⊕ Bool where
  toFun
    | D0.prin s => Sum.inl s
    | D0.e1 => Sum.inr true
    | D0.e2 => Sum.inr false
  invFun
    | Sum.inl s => D0.prin s
    | Sum.inr true => D0.e1
    | Sum.inr false => D0.e2
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with s | ⟨_ | _⟩ <;> rfl

private instance : Fintype D0 := Fintype.ofEquiv (C0 ⊕ Bool) d0Equiv.symm

private def d0Inf (a b : D0) : D0 :=
  match a, b with
  | D0.prin s, D0.prin t => D0.prin (s ∩ t)
  | D0.e1, D0.e1 => D0.e1
  | D0.e1, D0.e2 => D0.e1
  | D0.e2, D0.e1 => D0.e1
  | D0.e2, D0.e2 => D0.e2
  | D0.e2, D0.prin s => if s = Finset.univ then D0.e2 else D0.prin s
  | D0.prin s, D0.e2 => if s = Finset.univ then D0.e2 else D0.prin s
  | D0.e1, D0.prin s =>
    if 0 ∈ s ∧ 2 ∈ s then D0.e1 else if 0 ∈ s then D0.prin {0}
    else if 2 ∈ s then D0.prin {2} else D0.prin ∅
  | D0.prin s, D0.e1 =>
    if 0 ∈ s ∧ 2 ∈ s then D0.e1 else if 0 ∈ s then D0.prin {0}
    else if 2 ∈ s then D0.prin {2} else D0.prin ∅

private theorem toDown_d0Inf (a b : D0) : toDown (d0Inf a b) = toDown a ∩ toDown b := by
  revert a b
  decide

private instance : PartialOrder D0 where
  le a b := toDown a ⊆ toDown b
  le_refl _ := Finset.Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := toDown_injective (Finset.Subset.antisymm h1 h2)

private instance : DecidableRel ((· ≤ ·) : D0 → D0 → Prop) :=
  fun a b => inferInstanceAs (Decidable (toDown a ⊆ toDown b))

private theorem d0_le_top (a : D0) : a ≤ D0.prin Finset.univ := by
  revert a
  decide

private theorem d0_bot_le (a : D0) : D0.prin ∅ ≤ a := by
  revert a
  decide

private instance : SemilatticeInf D0 where
  inf := d0Inf
  inf_le_left a b := by
    change toDown (d0Inf a b) ⊆ toDown a
    rw [toDown_d0Inf]
    exact Finset.inter_subset_left
  inf_le_right a b := by
    change toDown (d0Inf a b) ⊆ toDown b
    rw [toDown_d0Inf]
    exact Finset.inter_subset_right
  le_inf a b c hab hac := by
    change toDown a ⊆ toDown (d0Inf b c)
    rw [toDown_d0Inf]
    exact Finset.subset_inter hab hac

private instance : OrderTop D0 where
  top := D0.prin Finset.univ
  le_top := d0_le_top

private instance : OrderBot D0 where
  bot := D0.prin ∅
  bot_le := d0_bot_le

private def d0Sup (a b : D0) : D0 :=
  (Finset.univ.filter fun c => a ≤ c ∧ b ≤ c).inf id

private instance : CompleteLattice D0 := by
  let sInfFn : Set D0 → D0 := fun S =>
    open Classical in (Finset.univ.filter fun x => x ∈ S).inf id
  let sSupFn : Set D0 → D0 := fun S =>
    open Classical in (Finset.univ.filter fun c => ∀ x ∈ S, x ≤ c).inf id
  refine
    { sup := d0Sup
      le_sup_left := fun a b => by
        refine Finset.le_inf fun c hc => ?_
        exact ((Finset.mem_filter.mp hc).2).1
      le_sup_right := fun a b => by
        refine Finset.le_inf fun c hc => ?_
        exact ((Finset.mem_filter.mp hc).2).2
      sup_le := fun a b c ha hb =>
        Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ha, hb⟩)
      sInf := sInfFn
      sSup := sSupFn
      isLUB_sSup := fun S => by
        classical
        refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · refine Finset.le_inf fun c hc => ?_
          exact (Finset.mem_filter.mp hc).2 a ha
        · exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
      isGLB_sInf := fun S => by
        classical
        refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
        · refine Finset.le_inf fun b hb => ?_
          exact ha (Finset.mem_filter.mp hb).2 }

private structure D1 : Type 1 where
  up :: down : D0

private instance : CompleteLattice D1 where
  le a b := a.down ≤ b.down
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm a b h1 h2 := by
    cases a; cases b
    congr 1
    exact le_antisymm h1 h2
  sup a b := D1.up (a.down ⊔ b.down)
  le_sup_left a b := le_sup_left (a := a.down) (b := b.down)
  le_sup_right a b := le_sup_right (a := a.down) (b := b.down)
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf a b := D1.up (a.down ⊓ b.down)
  inf_le_left a b := inf_le_left (a := a.down) (b := b.down)
  inf_le_right a b := inf_le_right (a := a.down) (b := b.down)
  le_inf _ _ _ h1 h2 := le_inf h1 h2
  top := D1.up ⊤
  le_top a := le_top (a := a.down)
  bot := D1.up ⊥
  bot_le a := bot_le (a := a.down)
  sInf S := D1.up (sInf (D1.down '' S))
  sSup S := D1.up (sSup (D1.down '' S))
  isLUB_sSup S :=
    And.intro
      (fun _ ha => le_sSup (α := D0) (Set.mem_image_of_mem D1.down ha))
      (fun _ ha => sSup_le (α := D0) fun _ ⟨_, hx, hxb⟩ => hxb ▸ ha hx)
  isGLB_sInf S :=
    And.intro
      (fun _ ha => sInf_le (α := D0) (Set.mem_image_of_mem D1.down ha))
      (fun _ ha => le_sInf (α := D0) fun _ ⟨_, hx, hxb⟩ => hxb ▸ ha hx)

private instance instSmallCategoryC0 : SmallCategory C0 := Preorder.smallCategory C0

private instance (a b : C0) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => by rcases f with ⟨⟨_⟩⟩; rcases g with ⟨⟨_⟩⟩; rfl⟩

private instance instLargeCategoryD1 : LargeCategory D1 where
  Hom a b := PLift (a ≤ b)
  id _ := ⟨le_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

private instance (a b : D1) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (PLift (a ≤ b)))

private instance : HasLimitsOfSize.{0, 0} C0 where
  has_limits_of_shape J _ := HasLimitsOfShape.mk fun F =>
    open Classical in
    HasLimit.mk
      { cone :=
          { pt := (Finset.univ.filter fun x : C0 => ∀ j, x ≤ F.obj j).sup id
            π := { app := fun j => homOfLE (Finset.sup_le fun _ hx => (Finset.mem_filter.mp hx).2 j) } }
        isLimit :=
          { lift := fun s =>
              homOfLE (Finset.le_sup (f := id)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ s.pt, fun j => leOfHom (s.π.app j)⟩))
            fac := fun _ _ => Subsingleton.elim _ _
            uniq := fun _ _ _ => Subsingleton.elim _ _ } }

private instance : HasColimitsOfSize.{0, 0} C0 where
  has_colimits_of_shape J _ := HasColimitsOfShape.mk fun F =>
    open Classical in
    HasColimit.mk
      { cocone :=
          { pt := (Finset.univ.filter fun x : C0 => ∀ j, F.obj j ≤ x).inf id
            ι := { app := fun j => homOfLE (Finset.le_inf fun _ hx => (Finset.mem_filter.mp hx).2 j) } }
        isColimit :=
          { desc := fun s =>
              homOfLE (Finset.inf_le (f := id)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ s.pt, fun j => leOfHom (s.ι.app j)⟩))
            fac := fun _ _ => Subsingleton.elim _ _
            uniq := fun _ _ _ => Subsingleton.elim _ _ } }

private instance : HasLimitsOfSize.{0, 0} D1 where
  has_limits_of_shape J _ := HasLimitsOfShape.mk fun F =>
    HasLimit.mk
      { cone :=
          { pt := ⨅ j, F.obj j
            π := { app := fun j => ⟨iInf_le _ j⟩ } }
        isLimit :=
          { lift := fun s => ⟨le_iInf fun j => (s.π.app j).down⟩
            fac := fun _ _ => Subsingleton.elim _ _
            uniq := fun _ _ _ => Subsingleton.elim _ _ } }

private instance : HasColimitsOfSize.{0, 0} D1 where
  has_colimits_of_shape J _ := HasColimitsOfShape.mk fun F =>
    HasColimit.mk
      { cocone :=
          { pt := ⨆ j, F.obj j
            ι := { app := fun j => ⟨le_iSup _ j⟩ } }
        isColimit :=
          { desc := fun s => ⟨iSup_le fun j => (s.ι.app j).down⟩
            fac := fun _ _ => Subsingleton.elim _ _
            uniq := fun _ _ _ => Subsingleton.elim _ _ } }

private def d1Monoidal : MonoidalCategory D1 where
  tensorObj a b := a ⊔ b
  whiskerLeft a _ _ f := ⟨sup_le_sup_left f.down a⟩
  whiskerRight f c := ⟨sup_le_sup_right f.down c⟩
  tensorHom f g := ⟨sup_le_sup f.down g.down⟩
  tensorUnit := ⊥
  associator a b c := eqToIso (sup_assoc a b c)
  leftUnitor a := eqToIso (bot_sup_eq a)
  rightUnitor a := eqToIso (sup_bot_eq a)
  tensorHom_def := by intros; apply Subsingleton.elim
  whiskerLeft_id := by intros; apply Subsingleton.elim
  id_whiskerRight := by intros; apply Subsingleton.elim
  associator_naturality := by intros; apply Subsingleton.elim
  leftUnitor_naturality := by intros; apply Subsingleton.elim
  rightUnitor_naturality := by intros; apply Subsingleton.elim
  pentagon := by intros; apply Subsingleton.elim
  triangle := by intros; apply Subsingleton.elim

private def d1Symmetric : @SymmetricCategory D1 instLargeCategoryD1 d1Monoidal := by
  letI : MonoidalCategory D1 := d1Monoidal
  letI : BraidedCategory D1 :=
    { braiding := fun a b => eqToIso (show (a ⊗ b) = (b ⊗ a) from sup_comm a b)
      braiding_naturality_left := by intros; apply Subsingleton.elim
      braiding_naturality_right := by intros; apply Subsingleton.elim
      hexagon_forward := by intros; apply Subsingleton.elim }
  exact { symmetry := by intros; apply Subsingleton.elim }

private theorem d1_unit_initial :
    Nonempty (IsInitial (@MonoidalCategory.tensorUnit D1 instLargeCategoryD1 d1Monoidal.toMonoidalCategoryStruct)) :=
  ⟨IsInitial.ofUniqueHom (fun x => ⟨show D0.prin ∅ ≤ x.down from d0_bot_le _⟩)
    (fun _ _ => Subsingleton.elim _ _)⟩

private theorem c0_coprod_eq_union (a b : C0) : (a ⨿ b) = a ∪ b := by
  apply le_antisymm
  · exact leOfHom (coprod.desc (homOfLE (Finset.subset_union_left : a ⊆ a ∪ b))
      (homOfLE (Finset.subset_union_right : b ⊆ a ∪ b)))
  · exact Finset.union_subset (leOfHom (coprod.inl : a ⟶ (a ⨿ b)))
      (leOfHom (coprod.inr : b ⟶ (a ⨿ b)))

private def coexpLeft (X : C0) : C0 ⥤ C0 where
  obj A := A \ X
  map f := homOfLE (Finset.sdiff_subset_sdiff (leOfHom f) Finset.Subset.rfl)

private theorem c0_coexp (X : C0) : (coprodRight X).IsRightAdjoint := by
  have hiff : ∀ A B : C0, A \ X ⊆ B ↔ A ⊆ B ∪ X := fun A B => by
    constructor
    · intro h x hx
      by_cases hxX : x ∈ X
      · exact Finset.mem_union_right _ hxX
      · exact Finset.mem_union_left _ (h (Finset.mem_sdiff.mpr ⟨hx, hxX⟩))
    · intro h x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxX⟩
      rcases Finset.mem_union.mp (h hxA) with hxB | hxX'
      · exact hxB
      · exact absurd hxX' hxX
  let adj : coexpLeft X ⊣ coprodRight X := Adjunction.mkOfHomEquiv
    { homEquiv := fun A B =>
        { toFun := fun f => homOfLE (by
            change A ≤ (B ⨿ X)
            rw [c0_coprod_eq_union]
            exact (hiff A B).mp (leOfHom f))
          invFun := fun g => homOfLE (by
            change A \ X ≤ B
            have hg : A ≤ (B ⨿ X) := leOfHom g
            rw [c0_coprod_eq_union] at hg
            exact (hiff A B).mpr hg)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }
  exact adj.isRightAdjoint

private theorem prin_le_prin_iff (s t : C0) : D0.prin s ≤ D0.prin t ↔ s ⊆ t := by
  constructor
  · intro h
    exact Finset.mem_powerset.mp (h (Finset.mem_powerset.mpr Finset.Subset.rfl))
  · intro h x hx
    exact Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hx).trans h)

private def iota : C0 ⥤ D1 where
  obj s := D1.up (D0.prin s)
  map f := ⟨(prin_le_prin_iff _ _).mpr (leOfHom f)⟩

private instance : iota.Full where
  map_surjective f := ⟨homOfLE ((prin_le_prin_iff _ _).mp f.down), Subsingleton.elim _ _⟩

private instance : iota.Faithful where
  map_injective _ := Subsingleton.elim _ _

private instance : PreservesFiniteLimits iota where
  preservesFiniteLimits J _ _ :=
    { preservesLimit := fun {F} =>
        { preserves := fun {c} hc => ⟨by
            refine IsLimit.mk (fun s => ?_) (fun _ _ => Subsingleton.elim _ _)
              (fun _ _ _ => Subsingleton.elim _ _)
            have hle : s.pt ≤ iota.obj c.pt := by
              change s.pt.down ≤ D0.prin c.pt
              intro x hx
              change x ∈ c.pt.powerset
              rw [Finset.mem_powerset]
              have hxF : ∀ j, x ≤ F.obj j := fun j => by
                have hj : s.pt ≤ iota.obj (F.obj j) := (s.π.app j).down
                exact Finset.mem_powerset.mp (hj hx)
              let c0 : Cone F :=
                { pt := x
                  π := { app := fun j => homOfLE (hxF j) } }
              exact leOfHom (hc.lift c0)
            exact ⟨hle⟩⟩ } }

private theorem iota_init (X : C0) (hX : IsInitial X) : Nonempty (IsInitial (iota.obj X)) := by
  have hbot : X = ∅ := le_antisymm (leOfHom (hX.to ∅)) (Finset.empty_subset X)
  subst hbot
  exact ⟨IsInitial.ofUniqueHom (fun _ => ⟨d0_bot_le _⟩) (fun _ _ => Subsingleton.elim _ _)⟩

private theorem le_iSup_of_d0 (a : D0) (d : D0)
    (hd : ∀ s : C0, D0.prin s ≤ a → D0.prin s ≤ d) : a ≤ d := by
  cases a with
  | prin s => exact hd s le_rfl
  | e1 =>
    have h0 : D0.prin {0} ≤ d := hd {0} (by decide)
    have h2 : D0.prin {2} ≤ d := hd {2} (by decide)
    have he : D0.e1 ≤ D0.prin {0} ⊔ D0.prin {2} := by decide
    exact he.trans (sup_le h0 h2)
  | e2 =>
    have h01 : D0.prin {0, 1} ≤ d := hd {0, 1} (by decide)
    have h02 : D0.prin {0, 2} ≤ d := hd {0, 2} (by decide)
    have h12 : D0.prin {1, 2} ≤ d := hd {1, 2} (by decide)
    have he : D0.e2 ≤ D0.prin {0, 1} ⊔ D0.prin {0, 2} ⊔ D0.prin {1, 2} := by decide
    exact he.trans (sup_le (sup_le h01 h02) h12)

private theorem iota_dense :
    ∃ adj : elementsColimit iota ⊣ restrictedYoneda iota, IsIso adj.counit := by
  let adj : elementsColimit iota ⊣ restrictedYoneda iota := Adjunction.mkOfHomEquiv
    { homEquiv := fun P A =>
        { toFun := fun f =>
            { app := fun X => TypeCat.ofHom fun x =>
                colimit.ι ((CategoryOfElements.π P).leftOp ⋙ iota) (Opposite.op ⟨X, x⟩) ≫ f
              naturality := fun _ _ _ => by ext x; exact @Subsingleton.elim (iota.obj _ ⟶ A) inferInstance _ _ }
          invFun := fun α =>
            colimit.desc ((CategoryOfElements.π P).leftOp ⋙ iota)
              { pt := A
                ι :=
                  { app := fun j => α.app j.unop.1 j.unop.2
                    naturality := fun _ _ _ => Subsingleton.elim _ _ } }
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => by ext X x; exact @Subsingleton.elim (iota.obj X.unop ⟶ A) inferInstance _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => by ext X x; exact @Subsingleton.elim (iota.obj X.unop ⟶ _) inferInstance _ _ }
  have (A : D1) : IsIso (adj.counit.app A) := by
    have hle : A ≤ (elementsColimit iota).obj ((restrictedYoneda iota).obj A) := by
      change A.down ≤ ((elementsColimit iota).obj ((restrictedYoneda iota).obj A)).down
      refine le_iSup_of_d0 A.down _ fun s hs => ?_
      let j : ((restrictedYoneda iota).obj A).Elementsᵒᵖ :=
        Opposite.op ⟨Opposite.op s, ⟨hs⟩⟩
      exact (colimit.ι ((CategoryOfElements.π ((restrictedYoneda iota).obj A)).leftOp ⋙ iota) j).down
    exact ⟨⟨⟨hle⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact ⟨adj, NatIso.isIso_of_isIso_app adj.counit⟩

private theorem colimitCoprod_le_iff (A B Z : D1) :
    colimitCoprod iota A B ≤ Z ↔
      ∀ s t : C0, D0.prin s ≤ A.down → D0.prin t ≤ B.down → D0.prin (s ∪ t) ≤ Z.down := by
  constructor
  · intro h s t hs ht
    let j1 : ((restrictedYoneda iota).obj A).Elementsᵒᵖ := Opposite.op ⟨Opposite.op s, ⟨hs⟩⟩
    let j2 : ((restrictedYoneda iota).obj B).Elementsᵒᵖ := Opposite.op ⟨Opposite.op t, ⟨ht⟩⟩
    have hj : iota.obj (s ⨿ t) ≤ colimitCoprod iota A B :=
      (colimit.ι (pairCoprodDiagram iota A B) (j1, j2)).down
    have hst : iota.obj (s ⨿ t) ≤ Z := hj.trans h
    change D0.prin (s ⨿ t) ≤ Z.down at hst
    rwa [c0_coprod_eq_union] at hst
  · intro h
    have hle : colimit (pairCoprodDiagram iota A B) ⟶ Z :=
      colimit.desc (pairCoprodDiagram iota A B)
        { pt := Z
          ι :=
            { app := fun p => ⟨by
                have hst := h p.1.unop.1.unop p.2.unop.1.unop p.1.unop.2.down p.2.unop.2.down
                change D0.prin (p.1.unop.1.unop ⨿ p.2.unop.1.unop) ≤ Z.down
                rwa [c0_coprod_eq_union]⟩
              naturality := fun _ _ _ => Subsingleton.elim _ _ } }
    exact hle.down

private theorem colimitCoprod_eq_of_le (A B E : D1)
    (h1 : ∀ s t : C0, D0.prin s ≤ A.down → D0.prin t ≤ B.down → D0.prin (s ∪ t) ≤ E.down)
    (h2 : ∀ Z : D1, (∀ s t : C0, D0.prin s ≤ A.down → D0.prin t ≤ B.down →
      D0.prin (s ∪ t) ≤ Z.down) → E ≤ Z) :
    colimitCoprod iota A B = E := by
  apply le_antisymm
  · exact (colimitCoprod_le_iff A B E).mpr h1
  · exact h2 (colimitCoprod iota A B) ((colimitCoprod_le_iff A B (colimitCoprod iota A B)).mp le_rfl)

private theorem e1_tensor_one :
    colimitCoprod iota (D1.up D0.e1) (D1.up (D0.prin {1})) = D1.up D0.e2 := by
  refine colimitCoprod_eq_of_le _ _ _ ?_ ?_
  · intro s t hs ht
    have hs' : s ∈ toDown D0.e1 := hs (Finset.mem_powerset.mpr Finset.Subset.rfl)
    have ht' : t ∈ toDown (D0.prin {1}) := ht (Finset.mem_powerset.mpr Finset.Subset.rfl)
    revert s t hs' ht'
    decide
  · intro Z hZ
    have h01 : D0.prin {0, 1} ≤ Z.down := by
      simpa using hZ {0} {1} (by decide) (by decide)
    have h12 : D0.prin {1, 2} ≤ Z.down := by
      simpa [Finset.pair_comm] using hZ {2} {1} (by decide) (by decide)
    have hsup : D0.e2 ≤ D0.prin {0, 1} ⊔ D0.prin {1, 2} := by decide
    exact hsup.trans (sup_le h01 h12)

private theorem e2_tensor_one :
    colimitCoprod iota (D1.up D0.e2) (D1.up (D0.prin {1})) = D1.up (D0.prin Finset.univ) := by
  refine colimitCoprod_eq_of_le _ _ _ ?_ ?_
  · intro _ _ _ _
    exact d0_le_top _
  · intro Z hZ
    have htop : D0.prin ({0, 2} ∪ {1}) ≤ Z.down := hZ {0, 2} {1} (by decide) (by decide)
    have hu : ({0, 2} ∪ {1} : C0) = Finset.univ := by decide
    rw [hu] at htop
    exact htop

private theorem one_tensor_one :
    colimitCoprod iota (D1.up (D0.prin {1})) (D1.up (D0.prin {1})) = D1.up (D0.prin {1}) := by
  refine colimitCoprod_eq_of_le _ _ _ ?_ ?_
  · intro s t hs ht
    have hs' : s ⊆ {1} := Finset.mem_powerset.mp (hs (Finset.mem_powerset.mpr Finset.Subset.rfl))
    have ht' : t ⊆ {1} := Finset.mem_powerset.mp (ht (Finset.mem_powerset.mpr Finset.Subset.rfl))
    exact (prin_le_prin_iff _ _).mpr (Finset.union_subset hs' ht')
  · intro Z hZ
    have h1 : ({1} ∪ {1} : C0) = {1} := by decide
    have hZ1 := hZ {1} {1} le_rfl le_rfl
    rw [h1] at hZ1
    exact hZ1

end

end OMA.S_mo_265924

open OMA.S_mo_265924 CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265924.main) := by
  intro h
  obtain ⟨hI⟩ := d1_unit_initial
  obtain ⟨M, _, hM⟩ := h d1Monoidal d1Symmetric hI c0_coexp iota
    (fun X hX => Classical.choice (iota_init X hX)) iota_dense
  let A : D1 := D1.up D0.e1
  let B : D1 := D1.up (D0.prin {1})
  have iso_eq : ∀ X Y : D1, (X ≅ Y) → X = Y := fun X Y e =>
    le_antisymm e.hom.down e.inv.down
  have hAB : @MonoidalCategory.tensorObj D1 _ M.toMonoidalCategoryStruct A B = D1.up D0.e2 := by
    obtain ⟨e⟩ := hM A B
    exact (iso_eq _ _ e).trans e1_tensor_one
  have hBC : @MonoidalCategory.tensorObj D1 _ M.toMonoidalCategoryStruct B B = B := by
    obtain ⟨e⟩ := hM B B
    exact (iso_eq _ _ e).trans one_tensor_one
  have hL : @MonoidalCategory.tensorObj D1 _ M.toMonoidalCategoryStruct
      (@MonoidalCategory.tensorObj D1 _ M.toMonoidalCategoryStruct A B) B =
      D1.up (D0.prin Finset.univ) := by
    rw [hAB]
    obtain ⟨e⟩ := hM (D1.up D0.e2) B
    exact (iso_eq _ _ e).trans e2_tensor_one
  have hR : @MonoidalCategory.tensorObj D1 _ M.toMonoidalCategoryStruct A
      (@MonoidalCategory.tensorObj D1 _ M.toMonoidalCategoryStruct B B) = D1.up D0.e2 := by
    rw [hBC]
    exact hAB
  have hassoc := @MonoidalCategory.associator D1 instLargeCategoryD1 M.toMonoidalCategoryStruct A B B
  have heq := iso_eq _ _ hassoc
  rw [hL, hR] at heq
  have h0 : D0.prin Finset.univ = D0.e2 := congrArg D1.down heq
  cases h0
