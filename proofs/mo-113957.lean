import OMAStatements.S_mo_113957

namespace OMA.P_mo_113957

open CategoryTheory
open OMA.S_mo_113957

/-! ### Helper lemmas for functor equality and `Z2Groupoid` / `Z2Functor` -/

lemma map_eq_of_eq {C D : Type} [Category.{0, 0} C] [Category.{0, 0} D]
    {F G : C ⥤ D} (h : F = G) {x y : C} (f : x ⟶ y) :
    F.map f ≫ eqToHom (congrArg (fun K => K.obj y) h) =
      eqToHom (congrArg (fun K => K.obj x) h) ≫ G.map f := by
  subst h
  simp

lemma eqToHom_naturality_functor {C D : Type} [Category.{0, 0} C] [Category.{0, 0} D]
    (F : C ⥤ D) {x y : C} (h : x = y) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst h
  simp

lemma z2Functor_ext {X Y : Z2Groupoid} {F G : Z2Functor X Y}
    (h : F.functor = G.functor) : F = G := by
  cases F
  cases G
  cases h
  rfl

lemma act_inv_obj (X : Z2Groupoid) (x : X.obj) : X.act.obj (X.act.obj x) = x :=
  congrArg (fun K => K.obj x) X.act_inv

lemma act_inv_map (X : Z2Groupoid) {x y : X.obj} (f : x ⟶ y) :
    X.act.map (X.act.map f) ≫ eqToHom (act_inv_obj X y) =
      eqToHom (act_inv_obj X x) ≫ f :=
  map_eq_of_eq X.act_inv f

lemma comm_obj {X Y : Z2Groupoid} (F : Z2Functor X Y) (x : X.obj) :
    F.functor.obj (X.act.obj x) = Y.act.obj (F.functor.obj x) :=
  congrArg (fun K => K.obj x) F.comm

lemma comm_map {X Y : Z2Groupoid} (F : Z2Functor X Y) {x y : X.obj} (f : x ⟶ y) :
    F.functor.map (X.act.map f) ≫ eqToHom (comm_obj F y) =
      eqToHom (comm_obj F x) ≫ Y.act.map (F.functor.map f) :=
  map_eq_of_eq F.comm f

lemma groupoid_map_inv {C D : Type} [Groupoid.{0, 0} C] [Groupoid.{0, 0} D]
    (F : C ⥤ D) {x y : C} (f : x ⟶ y) :
    F.map (Groupoid.inv f) = Groupoid.inv (F.map f) := by
  have h : F.map (Groupoid.inv f) ≫ F.map f = 𝟙 (F.obj y) := by
    rw [← F.map_comp, Groupoid.inv_comp, F.map_id]
  calc
    F.map (Groupoid.inv f) = F.map (Groupoid.inv f) ≫ 𝟙 (F.obj x) := (Category.comp_id _).symm
    _ = F.map (Groupoid.inv f) ≫ (F.map f ≫ Groupoid.inv (F.map f)) := by
          rw [Groupoid.comp_inv]
    _ = (F.map (Groupoid.inv f) ≫ F.map f) ≫ Groupoid.inv (F.map f) := by
          rw [Category.assoc]
    _ = Groupoid.inv (F.map f) := by rw [h, Category.id_comp]

lemma groupoid_inv_eqToHom {C : Type} [Groupoid.{0, 0} C] {x y : C} (h : x = y) :
    Groupoid.inv (eqToHom h) = eqToHom h.symm := by
  subst h
  simp

lemma groupoid_inv_comp_eq {C : Type} [Groupoid.{0, 0} C] {x y z : C}
    (f : x ⟶ y) (g : y ⟶ z) :
    Groupoid.inv (f ≫ g) = Groupoid.inv g ≫ Groupoid.inv f := by
  have h : (Groupoid.inv g ≫ Groupoid.inv f) ≫ (f ≫ g) = 𝟙 z := by
    rw [Category.assoc, ← Category.assoc (Groupoid.inv f) f g, Groupoid.inv_comp,
      Category.id_comp, Groupoid.inv_comp]
  calc
    Groupoid.inv (f ≫ g) = 𝟙 z ≫ Groupoid.inv (f ≫ g) := (Category.id_comp _).symm
    _ = ((Groupoid.inv g ≫ Groupoid.inv f) ≫ (f ≫ g)) ≫ Groupoid.inv (f ≫ g) := by rw [h]
    _ = (Groupoid.inv g ≫ Groupoid.inv f) ≫ ((f ≫ g) ≫ Groupoid.inv (f ≫ g)) := by
          rw [Category.assoc]
    _ = Groupoid.inv g ≫ Groupoid.inv f := by rw [Groupoid.comp_inv, Category.comp_id]

lemma groupoid_inv_of_comp_eq_id {C : Type} [Groupoid.{0, 0} C] {x y : C}
    (f : x ⟶ y) (g : y ⟶ x) (h : f ≫ g = 𝟙 x) : g = Groupoid.inv f := by
  calc
    g = 𝟙 y ≫ g := (Category.id_comp g).symm
    _ = (Groupoid.inv f ≫ f) ≫ g := by rw [Groupoid.inv_comp]
    _ = Groupoid.inv f ≫ (f ≫ g) := Category.assoc _ _ _
    _ = Groupoid.inv f := by rw [h, Category.comp_id]

/-! ### Part 1: `BZ2Obj` admits no Reedy structure -/

lemma part1 : IsEmpty (ReedyStructure BZ2Obj) := by
  refine ⟨fun R => ?_⟩
  let x : BZ2Obj := ⟨()⟩
  let f : x ⟶ x := true
  obtain ⟨y, f₁, f₂, hinv, hdir, hcomp⟩ := R.factor f
  have hy : y = x := by
    cases y with
    | mk u =>
      cases u
      rfl
  subst hy
  have hf₁ : f₁ = (false : x ⟶ x) := by
    rcases R.inverse_deg f₁ hinv with h | hlt
    · exact eq_of_heq (h rfl)
    · exact False.elim (Nat.lt_irrefl _ hlt)
  have hf₂ : f₂ = (false : x ⟶ x) := by
    rcases R.direct_deg f₂ hdir with h | hlt
    · exact eq_of_heq (h rfl)
    · exact False.elim (Nat.lt_irrefl _ hlt)
  rw [hf₁, hf₂] at hcomp
  change xor false false = true at hcomp
  cases hcomp

/-! ### Concrete test `Z2Groupoid`s for Part 2 (`→`) and Part 3 -/

/-- Discrete `ℤ/2`-groupoid on `Bool` with swap action. -/
structure DiscBoolObj where
  val : Bool
deriving DecidableEq

instance : Groupoid.{0, 0} DiscBoolObj where
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp h₁ h₂ := ⟨h₁.down.trans h₂.down⟩
  inv h := ⟨h.down.symm⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

abbrev z2DiscBool : Z2Groupoid where
  obj := DiscBoolObj
  grp := inferInstance
  act :=
    { obj := fun a => ⟨!a.val⟩
      map := fun h => ⟨by cases h.down; rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  act_inv := by
    refine Functor.ext (fun a => ?_) (fun a b f => ?_)
    · cases a with
      | mk v => simp
    · cases f with
      | up h =>
        subst h
        rfl

/-- `ℤ/2 × 𝕀`: two copies of the walking isomorphism swapped by `ℤ/2`. -/
structure BoolProdIndObj where
  side : Bool
  idx : Bool
deriving DecidableEq

instance : Groupoid.{0, 0} BoolProdIndObj where
  Hom a b := PLift (a.side = b.side)
  id _ := ⟨rfl⟩
  comp h₁ h₂ := ⟨h₁.down.trans h₂.down⟩
  inv h := ⟨h.down.symm⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

abbrev z2BoolProdInd : Z2Groupoid where
  obj := BoolProdIndObj
  grp := inferInstance
  act :=
    { obj := fun a => ⟨!a.side, a.idx⟩
      map := fun h => ⟨congrArg Bool.not h.down⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  act_inv := by
    refine Functor.ext (fun a => ?_) (fun a b f => ?_)
    · cases a with
      | mk s t => simp
    · rfl

def inclDiscToProd : Z2Functor z2DiscBool z2BoolProdInd where
  functor :=
    { obj := fun a => ⟨a.val, false⟩
      map := fun h => ⟨congrArg DiscBoolObj.val h.down⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  comm := by
    refine Functor.ext (fun _ => rfl) (fun _ _ _ => rfl)

lemma inclDiscToProd_trivCofib : IsInjectiveTrivialCofib inclDiscToProd := by
  refine ⟨?_, ?_⟩
  · intro a b h
    cases a with
    | mk va =>
      cases b with
      | mk vb =>
        cases h
        rfl
  · let e : CategoryTheory.Equivalence DiscBoolObj BoolProdIndObj :=
      CategoryTheory.Equivalence.mk inclDiscToProd.functor
        { obj := fun p => ⟨p.side⟩
          map := fun h => ⟨congrArg DiscBoolObj.mk h.down⟩
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
        (NatIso.ofComponents (fun a => Iso.refl a) (fun _ => rfl))
        (NatIso.ofComponents
          (fun p => ⟨⟨rfl⟩, ⟨rfl⟩, rfl, rfl⟩)
          (fun _ => rfl))
    exact e.isEquivalence_functor

/-- Indiscrete groupoid wrapper on any type `α`. -/
structure IndObj (α : Type) where
  val : α

instance (α : Type) : Groupoid.{0, 0} (IndObj α) where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  inv _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

abbrev z2IndBool : Z2Groupoid where
  obj := IndObj Bool
  grp := inferInstance
  act :=
    { obj := fun a => ⟨!a.val⟩
      map := fun _ => ()
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  act_inv := by
    refine Functor.ext (fun a => ?_) (fun _ _ _ => rfl)
    cases a with
    | mk v => simp

abbrev z2IndOptBool : Z2Groupoid where
  obj := IndObj (Option Bool)
  grp := inferInstance
  act :=
    { obj := fun a =>
        match a.val with
        | none => ⟨none⟩
        | some b => ⟨some (!b)⟩
      map := fun _ => ()
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  act_inv := by
    refine Functor.ext (fun a => ?_) (fun _ _ _ => rfl)
    cases a with
    | mk o =>
      cases o with
      | none => rfl
      | some b => simp

def inclIndBoolToOpt : Z2Functor z2IndBool z2IndOptBool where
  functor :=
    { obj := fun a => ⟨some a.val⟩
      map := fun _ => ()
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  comm := by
    refine Functor.ext (fun _ => rfl) (fun _ _ _ => rfl)

lemma inclIndBoolToOpt_trivCofib : IsInjectiveTrivialCofib inclIndBoolToOpt := by
  refine ⟨?_, ?_⟩
  · intro a b h
    cases a with
    | mk va =>
      cases b with
      | mk vb =>
        cases h
        rfl
  · let e : CategoryTheory.Equivalence (IndObj Bool) (IndObj (Option Bool)) :=
      CategoryTheory.Equivalence.mk inclIndBoolToOpt.functor
        { obj := fun o =>
            match o.val with
            | none => ⟨false⟩
            | some b => ⟨b⟩
          map := fun _ => ()
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
        (NatIso.ofComponents (fun a => ⟨(), (), rfl, rfl⟩) (fun _ => rfl))
        (NatIso.ofComponents (fun o => ⟨(), (), rfl, rfl⟩) (fun _ => rfl))
    exact e.isEquivalence_functor

abbrev z2Unit : Z2Groupoid where
  obj := IndObj Unit
  grp := inferInstance
  act := 𝟭 (IndObj Unit)
  act_inv := rfl

/-! ### Part 2 (`→`): injective fibration implies isofibration and homotopy fixed-point lifting -/

lemma isofib_of_injFib {X Y : Z2Groupoid} (p : Z2Functor X Y)
    (hp : IsInjectiveFibration p) : IsIsofibration p.functor := by
  intro x y' f
  let Fobj : DiscBoolObj → X.obj := fun a =>
    match a.val with
    | false => x
    | true => X.act.obj x
  let F : Z2Functor z2DiscBool X :=
    { functor :=
        { obj := Fobj
          map := fun {a b} h => eqToHom (congrArg Fobj h.down)
          map_id := fun _ => by simp
          map_comp := fun h₁ h₂ => by
            cases h₁ with
            | up e₁ =>
              cases h₂ with
              | up e₂ =>
                subst e₁
                subst e₂
                simp }
      comm := by
        refine Functor.ext (fun a => ?_) (fun a b h => ?_)
        · cases a with
          | mk v =>
            cases v with
            | false => rfl
            | true => exact (act_inv_obj X x).symm
        · cases h with
          | up e =>
            subst e
            cases a with
            | mk v =>
              cases v <;> simp [Fobj] }
  let Gobj : BoolProdIndObj → Y.obj := fun a =>
    match a.side, a.idx with
    | false, false => p.functor.obj x
    | false, true => y'
    | true, false => Y.act.obj (p.functor.obj x)
    | true, true => Y.act.obj y'
  let Gmap : ∀ {a b : BoolProdIndObj}, (a ⟶ b) → (Gobj a ⟶ Gobj b) := fun {a b} h =>
    match a, b, h with
    | ⟨false, false⟩, ⟨false, false⟩, _ => 𝟙 (p.functor.obj x)
    | ⟨false, false⟩, ⟨false, true⟩, _ => f
    | ⟨false, true⟩, ⟨false, false⟩, _ => Groupoid.inv f
    | ⟨false, true⟩, ⟨false, true⟩, _ => 𝟙 y'
    | ⟨true, false⟩, ⟨true, false⟩, _ => 𝟙 (Y.act.obj (p.functor.obj x))
    | ⟨true, false⟩, ⟨true, true⟩, _ => Y.act.map f
    | ⟨true, true⟩, ⟨true, false⟩, _ => Groupoid.inv (Y.act.map f)
    | ⟨true, true⟩, ⟨true, true⟩, _ => 𝟙 (Y.act.obj y')
    | ⟨false, _⟩, ⟨true, _⟩, ⟨h⟩ => False.elim (Bool.noConfusion h)
    | ⟨true, _⟩, ⟨false, _⟩, ⟨h⟩ => False.elim (Bool.noConfusion h)
  let G : Z2Functor z2BoolProdInd Y :=
    { functor :=
        { obj := Gobj
          map := Gmap
          map_id := fun a => by
            cases a with
            | mk s i => cases s <;> cases i <;> rfl
          map_comp := fun {a b c} h₁ h₂ => by
            cases a with
            | mk sa ia =>
              cases b with
              | mk sb ib =>
                cases c with
                | mk sc ic =>
                  cases h₁ with
                  | up hs₁ =>
                    cases h₂ with
                    | up hs₂ =>
                      dsimp only at hs₁ hs₂
                      subst hs₁
                      subst hs₂
                      cases sa <;> cases ia <;> cases ib <;> cases ic <;>
                        dsimp only [Gmap] <;>
                        first
                        | exact (Category.id_comp _).symm
                        | exact (Category.comp_id _).symm
                        | exact (Groupoid.comp_inv _).symm
                        | exact (Groupoid.inv_comp _).symm }
      comm := by
        refine Functor.ext (fun a => ?_) (fun a b h => ?_)
        · cases a with
          | mk s i =>
            cases s with
            | false => cases i <;> rfl
            | true =>
              cases i with
              | false => exact (act_inv_obj Y (p.functor.obj x)).symm
              | true => exact (act_inv_obj Y y').symm
        · cases a with
          | mk sa ia =>
            cases b with
            | mk sb ib =>
              cases h with
              | up hs =>
                dsimp only at hs
                subst hs
                cases sa with
                | false =>
                  cases ia with
                  | false =>
                    cases ib with
                    | false =>
                      change 𝟙 (Y.act.obj (p.functor.obj x)) =
                        𝟙 _ ≫ Y.act.map (𝟙 (p.functor.obj x)) ≫ 𝟙 _
                      simp
                    | true =>
                      change Y.act.map f = 𝟙 _ ≫ Y.act.map f ≫ 𝟙 _
                      simp
                  | true =>
                    cases ib with
                    | false =>
                      change Groupoid.inv (Y.act.map f) =
                        𝟙 _ ≫ Y.act.map (Groupoid.inv f) ≫ 𝟙 _
                      rw [groupoid_map_inv]
                      simp
                    | true =>
                      change 𝟙 (Y.act.obj y') = 𝟙 _ ≫ Y.act.map (𝟙 y') ≫ 𝟙 _
                      simp
                | true =>
                  cases ia with
                  | false =>
                    cases ib with
                    | false =>
                      change 𝟙 (p.functor.obj x) =
                        eqToHom (act_inv_obj Y (p.functor.obj x)).symm ≫
                          Y.act.map (𝟙 (Y.act.obj (p.functor.obj x))) ≫
                          eqToHom (act_inv_obj Y (p.functor.obj x))
                      simp
                    | true =>
                      change f = eqToHom (act_inv_obj Y (p.functor.obj x)).symm ≫
                        Y.act.map (Y.act.map f) ≫ eqToHom (act_inv_obj Y y')
                      rw [act_inv_map Y f]
                      simp
                  | true =>
                    cases ib with
                    | false =>
                      change Groupoid.inv f = eqToHom (act_inv_obj Y y').symm ≫
                        Y.act.map (Groupoid.inv (Y.act.map f)) ≫
                          eqToHom (act_inv_obj Y (p.functor.obj x))
                      rw [← groupoid_map_inv Y.act f, act_inv_map Y (Groupoid.inv f)]
                      simp
                    | true =>
                      change 𝟙 y' = eqToHom (act_inv_obj Y y').symm ≫
                        Y.act.map (𝟙 (Y.act.obj y')) ≫ eqToHom (act_inv_obj Y y')
                      simp }
  have hFG : F.comp p = inclDiscToProd.comp G := by
    apply z2Functor_ext
    refine Functor.ext (fun a => ?_) (fun a b h => ?_)
    · cases a with
      | mk v =>
        cases v with
        | false => rfl
        | true => exact comm_obj p x
    · cases h with
      | up e =>
        subst e
        cases a with
        | mk v =>
          cases v with
          | false =>
            change p.functor.map (𝟙 x) = 𝟙 _ ≫ 𝟙 (p.functor.obj x) ≫ 𝟙 _
            simp
          | true =>
            change p.functor.map (𝟙 (X.act.obj x)) =
              eqToHom (comm_obj p x) ≫ 𝟙 (Y.act.obj (p.functor.obj x)) ≫
                eqToHom (comm_obj p x).symm
            simp
  obtain ⟨H, hiH, hHp⟩ := hp inclDiscToProd inclDiscToProd_trivCofib F G hFG
  have hx0 : H.functor.obj ⟨false, false⟩ = x :=
    congrArg (fun K => K.functor.obj ⟨false⟩) hiH
  have hpx' : p.functor.obj (H.functor.obj ⟨false, true⟩) = y' :=
    congrArg (fun K => K.functor.obj ⟨false, true⟩) hHp
  let m01 : (⟨false, false⟩ : BoolProdIndObj) ⟶ ⟨false, true⟩ := ⟨rfl⟩
  refine ⟨H.functor.obj ⟨false, true⟩, hpx', eqToHom hx0.symm ≫ H.functor.map m01, ?_⟩
  have hmap := map_eq_of_eq (congrArg Z2Functor.functor hHp) m01
  have hpx0 : p.functor.obj (H.functor.obj ⟨false, false⟩) = p.functor.obj x :=
    congrArg (fun K => K.functor.obj ⟨false, false⟩) hHp
  calc
    p.functor.map (eqToHom hx0.symm ≫ H.functor.map m01) ≫ eqToHom hpx'
        = p.functor.map (eqToHom hx0.symm) ≫
            (p.functor.map (H.functor.map m01) ≫ eqToHom hpx') := by
          rw [p.functor.map_comp, Category.assoc]
    _ = eqToHom (congrArg p.functor.obj hx0.symm) ≫ (eqToHom hpx0 ≫ G.functor.map m01) := by
          rw [eqToHom_naturality_functor]
          exact congrArg (eqToHom (congrArg p.functor.obj hx0.symm) ≫ ·) hmap
    _ = G.functor.map m01 := by
          rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    _ = f := rfl

lemma hfp_of_injFib {X Y : Z2Groupoid} (p : Z2Functor X Y)
    (hp : IsInjectiveFibration p) : HasHomotopyFixedPointLifting p := by
  intro x u hu y hy f hf
  let v : X.act.obj x ⟶ x := X.act.map u ≫ eqToHom (act_inv_obj X x)
  have huv : u ≫ v = 𝟙 x := hu
  have hv_eq : v = Groupoid.inv u := groupoid_inv_of_comp_eq_id u v huv
  have hvu : v ≫ u = 𝟙 (X.act.obj x) := by
    rw [hv_eq, Groupoid.inv_comp]
  let Fobj : IndObj Bool → X.obj := fun a =>
    match a.val with
    | false => x
    | true => X.act.obj x
  let Fmap : ∀ {a b : IndObj Bool}, (a ⟶ b) → (Fobj a ⟶ Fobj b) := fun {a b} _ =>
    match a, b with
    | ⟨false⟩, ⟨false⟩ => 𝟙 x
    | ⟨false⟩, ⟨true⟩ => u
    | ⟨true⟩, ⟨false⟩ => v
    | ⟨true⟩, ⟨true⟩ => 𝟙 (X.act.obj x)
  let F : Z2Functor z2IndBool X :=
    { functor :=
        { obj := Fobj
          map := Fmap
          map_id := fun a => by cases a with | mk va => cases va <;> rfl
          map_comp := fun {a b c} _ _ => by
            cases a with
            | mk va =>
              cases b with
              | mk vb =>
                cases c with
                | mk vc =>
                  cases va <;> cases vb <;> cases vc <;>
                    dsimp only [Fmap] <;>
                    first
                    | exact (Category.id_comp _).symm
                    | exact (Category.comp_id _).symm
                    | exact huv.symm
                    | exact hvu.symm }
      comm := by
        refine Functor.ext (fun a => ?_) (fun a b _ => ?_)
        · cases a with
          | mk va =>
            cases va with
            | false => rfl
            | true => exact (act_inv_obj X x).symm
        · cases a with
          | mk va =>
            cases b with
            | mk vb =>
              cases va with
              | false =>
                cases vb with
                | false =>
                  change 𝟙 (X.act.obj x) = 𝟙 _ ≫ X.act.map (𝟙 x) ≫ 𝟙 _
                  simp
                | true =>
                  change v = 𝟙 (X.act.obj x) ≫ X.act.map u ≫ eqToHom (act_inv_obj X x)
                  simp [v]
              | true =>
                cases vb with
                | false =>
                  change u = eqToHom (act_inv_obj X x).symm ≫
                    X.act.map v ≫ 𝟙 (X.act.obj x)
                  rw [Category.comp_id]
                  dsimp only [v]
                  rw [X.act.map_comp, eqToHom_naturality_functor]
                  have h1 := act_inv_map X u
                  have h2 : eqToHom (act_inv_obj X x).symm ≫ X.act.map (X.act.map u) ≫
                      eqToHom (act_inv_obj X (X.act.obj x)) = u := by
                    rw [h1, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
                  simpa [Category.assoc] using h2.symm
                | true =>
                  change 𝟙 x = eqToHom (act_inv_obj X x).symm ≫
                    X.act.map (𝟙 (X.act.obj x)) ≫ eqToHom (act_inv_obj X x)
                  simp }
  let Gobj : IndObj (Option Bool) → Y.obj := fun a =>
    match a.val with
    | none => y
    | some false => p.functor.obj x
    | some true => Y.act.obj (p.functor.obj x)
  let phi : ∀ a : IndObj (Option Bool), Gobj a ⟶ y := fun a =>
    match a with
    | ⟨none⟩ => 𝟙 y
    | ⟨some false⟩ => f
    | ⟨some true⟩ => Y.act.map f ≫ eqToHom hy
  let G : Z2Functor z2IndOptBool Y :=
    { functor :=
        { obj := Gobj
          map := fun {a b} _ => phi a ≫ Groupoid.inv (phi b)
          map_id := fun a => Groupoid.comp_inv (phi a)
          map_comp := fun {a b c} _ _ => by
            rw [Category.assoc, ← Category.assoc (Groupoid.inv (phi b)),
              Groupoid.inv_comp, Category.id_comp] }
      comm := by
        have hobj : ∀ a : IndObj (Option Bool),
            Gobj (z2IndOptBool.act.obj a) = Y.act.obj (Gobj a) := by
          intro a
          cases a with
          | mk o =>
            cases o with
            | none => exact hy.symm
            | some b =>
              cases b with
              | false => rfl
              | true => exact (act_inv_obj Y (p.functor.obj x)).symm
        have hphi : ∀ a : IndObj (Option Bool),
            phi (z2IndOptBool.act.obj a) =
              eqToHom (hobj a) ≫ Y.act.map (phi a) ≫ eqToHom hy := by
          intro a
          cases a with
          | mk o =>
            cases o with
            | none =>
              change 𝟙 y = eqToHom hy.symm ≫ Y.act.map (𝟙 y) ≫ eqToHom hy
              simp
            | some b =>
              cases b with
              | false =>
                change Y.act.map f ≫ eqToHom hy = 𝟙 _ ≫ Y.act.map f ≫ eqToHom hy
                simp
              | true =>
                change f = eqToHom (act_inv_obj Y (p.functor.obj x)).symm ≫
                  Y.act.map (Y.act.map f ≫ eqToHom hy) ≫ eqToHom hy
                rw [Y.act.map_comp, eqToHom_naturality_functor, Category.assoc, eqToHom_trans]
                have h2 := act_inv_map Y f
                have h3 : eqToHom (act_inv_obj Y (p.functor.obj x)).symm ≫
                    (Y.act.map (Y.act.map f) ≫ eqToHom (act_inv_obj Y y)) = f := by
                  rw [h2, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
                simpa [Category.assoc] using h3.symm
        refine Functor.ext hobj (fun a b _ => ?_)
        change phi (z2IndOptBool.act.obj a) ≫ Groupoid.inv (phi (z2IndOptBool.act.obj b)) =
          eqToHom (hobj a) ≫ Y.act.map (phi a ≫ Groupoid.inv (phi b)) ≫ eqToHom (hobj b).symm
        rw [hphi a, hphi b, Y.act.map_comp, groupoid_map_inv,
          groupoid_inv_comp_eq, groupoid_inv_comp_eq,
          groupoid_inv_eqToHom, groupoid_inv_eqToHom]
        simp [Category.assoc] }
  have hpu_phi : p.functor.map u ≫ eqToHom (comm_obj p x) =
      phi ⟨some false⟩ ≫ Groupoid.inv (phi ⟨some true⟩) := by
    have h1 : (p.functor.map u ≫ eqToHom (comm_obj p x)) ≫ phi ⟨some true⟩ = phi ⟨some false⟩ := by
      change (p.functor.map u ≫ eqToHom (comm_obj p x)) ≫ (Y.act.map f ≫ eqToHom hy) = f
      simpa [Category.assoc] using hf
    calc
      p.functor.map u ≫ eqToHom (comm_obj p x)
          = (p.functor.map u ≫ eqToHom (comm_obj p x)) ≫
              (phi ⟨some true⟩ ≫ Groupoid.inv (phi ⟨some true⟩)) := by
            rw [Groupoid.comp_inv, Category.comp_id]
      _ = ((p.functor.map u ≫ eqToHom (comm_obj p x)) ≫ phi ⟨some true⟩) ≫
            Groupoid.inv (phi ⟨some true⟩) := by
            simp only [Category.assoc]
      _ = phi ⟨some false⟩ ≫ Groupoid.inv (phi ⟨some true⟩) := by rw [h1]
  have hFG : F.comp p = inclIndBoolToOpt.comp G := by
    apply z2Functor_ext
    refine Functor.ext (fun a => ?_) (fun a b _ => ?_)
    · cases a with
      | mk va =>
        cases va with
        | false => rfl
        | true => exact comm_obj p x
    · cases a with
      | mk va =>
        cases b with
        | mk vb =>
          cases va with
          | false =>
            cases vb with
            | false =>
              change p.functor.map (𝟙 x) =
                𝟙 _ ≫ (phi ⟨some false⟩ ≫ Groupoid.inv (phi ⟨some false⟩)) ≫ 𝟙 _
              rw [p.functor.map_id, Groupoid.comp_inv, Category.id_comp, Category.comp_id]
            | true =>
              change p.functor.map u = 𝟙 _ ≫ (phi ⟨some false⟩ ≫ Groupoid.inv (phi ⟨some true⟩)) ≫
                eqToHom (comm_obj p x).symm
              rw [Category.id_comp, ← hpu_phi, Category.assoc, eqToHom_trans, eqToHom_refl,
                Category.comp_id]
          | true =>
            cases vb with
            | false =>
              change p.functor.map v = eqToHom (comm_obj p x) ≫
                (phi ⟨some true⟩ ≫ Groupoid.inv (phi ⟨some false⟩)) ≫ 𝟙 _
              rw [Category.comp_id]
              have hv_inv : p.functor.map v = Groupoid.inv (p.functor.map u) := by
                rw [hv_eq, groupoid_map_inv]
              have hinv_eq : Groupoid.inv (p.functor.map u ≫ eqToHom (comm_obj p x)) =
                  Groupoid.inv (phi ⟨some false⟩ ≫ Groupoid.inv (phi ⟨some true⟩)) :=
                congrArg Groupoid.inv hpu_phi
              rw [groupoid_inv_comp_eq, groupoid_inv_comp_eq, groupoid_inv_eqToHom] at hinv_eq
              have hinv_inv : Groupoid.inv (Groupoid.inv (phi ⟨some true⟩)) = phi ⟨some true⟩ :=
                (groupoid_inv_of_comp_eq_id (Groupoid.inv (phi ⟨some true⟩))
                  (phi ⟨some true⟩) (Groupoid.inv_comp (phi ⟨some true⟩))).symm
              rw [hinv_inv] at hinv_eq
              rw [hv_inv]
              calc
                Groupoid.inv (p.functor.map u)
                    = eqToHom (comm_obj p x) ≫
                        (eqToHom (comm_obj p x).symm ≫ Groupoid.inv (p.functor.map u)) := by
                      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
                _ = eqToHom (comm_obj p x) ≫ (phi ⟨some true⟩ ≫ Groupoid.inv (phi ⟨some false⟩)) := by
                      rw [hinv_eq]
            | true =>
              change p.functor.map (𝟙 (X.act.obj x)) =
                eqToHom (comm_obj p x) ≫ (phi ⟨some true⟩ ≫ Groupoid.inv (phi ⟨some true⟩)) ≫
                  eqToHom (comm_obj p x).symm
              rw [p.functor.map_id, Groupoid.comp_inv, Category.id_comp, eqToHom_trans, eqToHom_refl]
  obtain ⟨H, hiH, hHp⟩ := hp inclIndBoolToOpt inclIndBoolToOpt_trivCofib F G hFG
  let x' : X.obj := H.functor.obj ⟨none⟩
  have hx' : X.act.obj x' = x' := (comm_obj H ⟨none⟩).symm
  have hpx' : p.functor.obj x' = y := congrArg (fun K => K.functor.obj ⟨none⟩) hHp
  have hHf : H.functor.obj ⟨some false⟩ = x := congrArg (fun K => K.functor.obj ⟨false⟩) hiH
  have hHt : H.functor.obj ⟨some true⟩ = X.act.obj x := congrArg (fun K => K.functor.obj ⟨true⟩) hiH
  let g : x ⟶ x' :=
    eqToHom hHf.symm ≫ H.functor.map (() : (⟨some false⟩ : IndObj (Option Bool)) ⟶ ⟨none⟩)
  refine ⟨x', hx', hpx', g, ?_, ?_⟩
  · let mfn : (⟨some false⟩ : z2IndOptBool.obj) ⟶ (⟨none⟩ : z2IndOptBool.obj) := ()
    have hpf : p.functor.obj (H.functor.obj ⟨some false⟩) = G.functor.obj ⟨some false⟩ :=
      congrArg (fun K => K.functor.obj ⟨some false⟩) hHp
    have hmap : p.functor.map (H.functor.map mfn) ≫ eqToHom hpx' =
        eqToHom hpf ≫ G.functor.map mfn :=
      map_eq_of_eq (congrArg Z2Functor.functor hHp) mfn
    calc
      p.functor.map g ≫ eqToHom hpx'
          = p.functor.map (eqToHom hHf.symm) ≫
              (p.functor.map (H.functor.map mfn) ≫ eqToHom hpx') := by
            rw [p.functor.map_comp, Category.assoc]
      _ = eqToHom (congrArg p.functor.obj hHf.symm) ≫
            (eqToHom hpf ≫ G.functor.map mfn) := by
            rw [eqToHom_naturality_functor, hmap]
      _ = G.functor.map mfn := by
            rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      _ = f := by
            change f ≫ Groupoid.inv (𝟙 y) = f
            simp
  · let mfn : (⟨some false⟩ : z2IndOptBool.obj) ⟶ (⟨none⟩ : z2IndOptBool.obj) := ()
    let mtn : (⟨some true⟩ : z2IndOptBool.obj) ⟶ (⟨none⟩ : z2IndOptBool.obj) := ()
    let mft : (⟨some false⟩ : z2IndOptBool.obj) ⟶ (⟨some true⟩ : z2IndOptBool.obj) := ()
    have hHcomm : H.functor.map mtn ≫ eqToHom (comm_obj H ⟨none⟩) =
        eqToHom (comm_obj H ⟨some false⟩) ≫ X.act.map (H.functor.map mfn) :=
      comm_map H mfn
    have h1 : H.functor.map mft ≫ eqToHom hHt = eqToHom hHf ≫ u :=
      map_eq_of_eq (congrArg Z2Functor.functor hiH)
        (x := (⟨false⟩ : z2IndBool.obj)) (y := (⟨true⟩ : z2IndBool.obj)) ()
    have hcomp_H : H.functor.map mft ≫ H.functor.map mtn = H.functor.map mfn := by
      rw [← H.functor.map_comp]; rfl
    have hHact :
        X.act.map (H.functor.map mfn) ≫ eqToHom hx' =
        eqToHom (comm_obj H ⟨some false⟩).symm ≫ H.functor.map mtn := by
      calc
        X.act.map (H.functor.map mfn) ≫ eqToHom hx'
            = eqToHom (comm_obj H ⟨some false⟩).symm ≫
                (eqToHom (comm_obj H ⟨some false⟩) ≫
                  X.act.map (H.functor.map mfn)) ≫ eqToHom hx' := by
              simp [Category.assoc]
        _ = eqToHom (comm_obj H ⟨some false⟩).symm ≫
              (H.functor.map mtn ≫ eqToHom (comm_obj H ⟨none⟩)) ≫ eqToHom hx' := by
              rw [← hHcomm]
        _ = eqToHom (comm_obj H ⟨some false⟩).symm ≫ H.functor.map mtn := by
              simp [Category.assoc]
    calc
      u ≫ X.act.map g ≫ eqToHom hx'
          = u ≫ X.act.map (eqToHom hHf.symm) ≫
              (X.act.map (H.functor.map mfn) ≫ eqToHom hx') := by
            rw [X.act.map_comp, Category.assoc]
      _ = u ≫ eqToHom (congrArg X.act.obj hHf.symm) ≫
            (eqToHom (comm_obj H ⟨some false⟩).symm ≫ H.functor.map mtn) := by
            rw [eqToHom_naturality_functor, hHact]
      _ = (u ≫ eqToHom hHt.symm) ≫ H.functor.map mtn := by
            rw [← Category.assoc (eqToHom (congrArg X.act.obj hHf.symm)), eqToHom_trans,
              ← Category.assoc]
      _ = (eqToHom hHf.symm ≫ H.functor.map mft) ≫ H.functor.map mtn := by
            have hu_eq : eqToHom hHf.symm ≫ H.functor.map mft = u ≫ eqToHom hHt.symm := by
              calc
                eqToHom hHf.symm ≫ H.functor.map mft
                    = eqToHom hHf.symm ≫
                        (H.functor.map mft ≫ eqToHom hHt) ≫ eqToHom hHt.symm := by
                      simp [Category.assoc]
                _ = eqToHom hHf.symm ≫ (eqToHom hHf ≫ u) ≫ eqToHom hHt.symm := by
                      rw [h1]
                _ = u ≫ eqToHom hHt.symm := by
                      simp [Category.assoc]
            rw [hu_eq]
      _ = g := by
            rw [Category.assoc, hcomp_H]

/-! ### Part 2 (`←`): isofibration + homotopy fixed-point lifting implies injective fibration -/

section Converse

open Classical

private def orbRel (B : Z2Groupoid) (b₁ b₂ : B.obj) : Prop :=
  b₁ = b₂ ∨ b₁ = B.act.obj b₂

private def orbSetoid (B : Z2Groupoid) : Setoid B.obj where
  r := orbRel B
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun {a b} h => by
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (act_inv_obj B b).symm
      trans := fun {a b c} h₁ h₂ => by
        rcases h₁ with rfl | rfl
        · exact h₂
        · rcases h₂ with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (act_inv_obj B c) }

private noncomputable def orbRep (B : Z2Groupoid) (b : B.obj) : B.obj :=
  Quotient.out (Quotient.mk (orbSetoid B) b)

private lemma orbRep_act (B : Z2Groupoid) (b : B.obj) :
    orbRep B (B.act.obj b) = orbRep B b := by
  dsimp [orbRep]
  congr 1
  exact Quotient.sound (Or.inr rfl)

private lemma orbRep_eq_or_act (B : Z2Groupoid) (b : B.obj) :
    orbRep B b = b ∨ orbRep B b = B.act.obj b :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orbSetoid B) b))

private lemma orbRep_act_eq (B : Z2Groupoid) (b : B.obj) (hbr : b ≠ orbRep B b) :
    B.act.obj (orbRep B b) = b := by
  rcases orbRep_eq_or_act B b with h1 | h2
  · exact False.elim (hbr h1.symm)
  · calc
      B.act.obj (orbRep B b) = B.act.obj (B.act.obj b) := congrArg B.act.obj h2
      _ = b := act_inv_obj B b

private lemma in_range_iff_act {A B : Z2Groupoid} (i : Z2Functor A B) (b : B.obj) :
    (∃ a : A.obj, i.functor.obj a = b) ↔ (∃ a : A.obj, i.functor.obj a = B.act.obj b) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨A.act.obj a, comm_obj i a⟩
  · rintro ⟨a, ha⟩
    refine ⟨A.act.obj a, ?_⟩
    rw [comm_obj i a, ha, act_inv_obj B b]

/-- Per-object lifting data on `B.obj` used to assemble the equivariant lift `H : B → X`. -/
private structure ObjLift {A B X Y : Z2Groupoid} (p : Z2Functor X Y) (i : Z2Functor A B)
    (F : Z2Functor A X) (G : Z2Functor B Y)
    (hFG_obj : ∀ a : A.obj, p.functor.obj (F.functor.obj a) = G.functor.obj (i.functor.obj a))
    (b : B.obj) where
  a : A.obj
  γ : i.functor.obj a ⟶ b
  x : X.obj
  hpx : p.functor.obj x = G.functor.obj b
  γLift : F.functor.obj a ⟶ x
  hpγ : p.functor.map γLift ≫ eqToHom hpx = eqToHom (hFG_obj a) ≫ G.functor.map γ

/-- Lifting context packaging a square `F.comp p = i.comp G` with `i` an injective trivial
cofibration and `p` satisfying `IsIsofibration` and `HasHomotopyFixedPointLifting`. -/
private structure LiftCtx where
  A : Z2Groupoid
  B : Z2Groupoid
  X : Z2Groupoid
  Y : Z2Groupoid
  p : Z2Functor X Y
  i : Z2Functor A B
  F : Z2Functor A X
  G : Z2Functor B Y
  hiso : IsIsofibration p.functor
  hhfp : HasHomotopyFixedPointLifting p
  hinj : Function.Injective i.functor.obj
  [heq : i.functor.IsEquivalence]
  hFG : F.comp p = i.comp G

local instance (ctx : LiftCtx) : ctx.i.functor.IsEquivalence := ctx.heq

private lemma LiftCtx.hFG_obj (ctx : LiftCtx) (a : ctx.A.obj) :
    ctx.p.functor.obj (ctx.F.functor.obj a) = ctx.G.functor.obj (ctx.i.functor.obj a) :=
  congrArg (fun K => K.functor.obj a) ctx.hFG

private lemma LiftCtx.hFG_map (ctx : LiftCtx) {a₁ a₂ : ctx.A.obj} (m : a₁ ⟶ a₂) :
    ctx.p.functor.map (ctx.F.functor.map m) ≫ eqToHom (ctx.hFG_obj a₂) =
      eqToHom (ctx.hFG_obj a₁) ≫ ctx.G.functor.map (ctx.i.functor.map m) :=
  map_eq_of_eq (congrArg Z2Functor.functor ctx.hFG) m

private noncomputable def LiftCtx.freeLift (ctx : LiftCtx) (r : ctx.B.obj) :
    ObjLift ctx.p ctx.i ctx.F ctx.G ctx.hFG_obj r :=
  let a₀ := ctx.i.functor.objPreimage r
  let γ₀ : ctx.i.functor.obj a₀ ⟶ r := (ctx.i.functor.objObjPreimageIso r).hom
  let f : ctx.p.functor.obj (ctx.F.functor.obj a₀) ⟶ ctx.G.functor.obj r :=
    eqToHom (ctx.hFG_obj a₀) ≫ ctx.G.functor.map γ₀
  let h := ctx.hiso (ctx.F.functor.obj a₀) (ctx.G.functor.obj r) f
  let x' := Classical.choose h
  let hx' := Classical.choose (Classical.choose_spec h)
  let g := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let hg := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  ⟨a₀, γ₀, x', hx', g, hg⟩

private noncomputable def LiftCtx.fixLift (ctx : LiftCtx) (b : ctx.B.obj)
    (hb : ctx.B.act.obj b = b) :
    Σ' (d : ObjLift ctx.p ctx.i ctx.F ctx.G ctx.hFG_obj b) (hx : ctx.X.act.obj d.x = d.x),
      let u : d.a ⟶ ctx.A.act.obj d.a :=
        ctx.i.functor.preimage (d.γ ≫ eqToHom hb.symm ≫ ctx.B.act.map (Groupoid.inv d.γ) ≫
          eqToHom (comm_obj ctx.i d.a).symm)
      ctx.F.functor.map u ≫ eqToHom (comm_obj ctx.F d.a) ≫
        ctx.X.act.map d.γLift ≫ eqToHom hx = d.γLift := by
  let a₀ := ctx.i.functor.objPreimage b
  let γ₀ : ctx.i.functor.obj a₀ ⟶ b := (ctx.i.functor.objObjPreimageIso b).hom
  let u : a₀ ⟶ ctx.A.act.obj a₀ :=
    ctx.i.functor.preimage (γ₀ ≫ eqToHom hb.symm ≫ ctx.B.act.map (Groupoid.inv γ₀) ≫
      eqToHom (comm_obj ctx.i a₀).symm)
  have hiu : ctx.i.functor.map u =
      γ₀ ≫ eqToHom hb.symm ≫ ctx.B.act.map (Groupoid.inv γ₀) ≫ eqToHom (comm_obj ctx.i a₀).symm :=
    ctx.i.functor.map_preimage _
  have hiu_γ : ctx.i.functor.map u ≫ eqToHom (comm_obj ctx.i a₀) ≫
      ctx.B.act.map γ₀ ≫ eqToHom hb = γ₀ := by
    rw [hiu]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (ctx.B.act.map (Groupoid.inv γ₀)), ← ctx.B.act.map_comp,
      Groupoid.inv_comp, ctx.B.act.map_id]
    simp
  have hu_inv : u ≫ ctx.A.act.map u ≫ eqToHom (act_inv_obj ctx.A a₀) = 𝟙 a₀ := by
    apply ctx.i.functor.map_injective
    rw [ctx.i.functor.map_comp, ctx.i.functor.map_comp, eqToHom_naturality_functor,
      ctx.i.functor.map_id]
    have h1 : ctx.i.functor.map (ctx.A.act.map u) ≫
          eqToHom (congrArg ctx.i.functor.obj (act_inv_obj ctx.A a₀)) =
        eqToHom (comm_obj ctx.i a₀) ≫ ctx.B.act.map (ctx.i.functor.map u) ≫
          eqToHom (comm_obj ctx.i (ctx.A.act.obj a₀)).symm ≫
            eqToHom (congrArg ctx.i.functor.obj (act_inv_obj ctx.A a₀)) := by
      have hc := comm_map ctx.i u
      calc
        ctx.i.functor.map (ctx.A.act.map u) ≫
            eqToHom (congrArg ctx.i.functor.obj (act_inv_obj ctx.A a₀))
            = (ctx.i.functor.map (ctx.A.act.map u) ≫ eqToHom (comm_obj ctx.i (ctx.A.act.obj a₀))) ≫
                eqToHom (comm_obj ctx.i (ctx.A.act.obj a₀)).symm ≫
                  eqToHom (congrArg ctx.i.functor.obj (act_inv_obj ctx.A a₀)) := by
              simp [Category.assoc]
        _ = (eqToHom (comm_obj ctx.i a₀) ≫ ctx.B.act.map (ctx.i.functor.map u)) ≫
              eqToHom (comm_obj ctx.i (ctx.A.act.obj a₀)).symm ≫
                eqToHom (congrArg ctx.i.functor.obj (act_inv_obj ctx.A a₀)) := by
              rw [hc]
        _ = eqToHom (comm_obj ctx.i a₀) ≫ ctx.B.act.map (ctx.i.functor.map u) ≫
              eqToHom (comm_obj ctx.i (ctx.A.act.obj a₀)).symm ≫
                eqToHom (congrArg ctx.i.functor.obj (act_inv_obj ctx.A a₀)) := by
              simp [Category.assoc]
    rw [h1, hiu]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ctx.B.act.map_comp, eqToHom_naturality_functor]
    have hact_gamma :
        ctx.B.act.map (ctx.B.act.map (Groupoid.inv γ₀)) ≫
          eqToHom (act_inv_obj ctx.B (ctx.i.functor.obj a₀)) =
        eqToHom (act_inv_obj ctx.B b) ≫ Groupoid.inv γ₀ := act_inv_map ctx.B (Groupoid.inv γ₀)
    have hmid :
        ctx.B.act.map (Groupoid.inv γ₀) ≫ ctx.B.act.map γ₀ = 𝟙 (ctx.B.act.obj b) := by
      rw [← ctx.B.act.map_comp, Groupoid.inv_comp, ctx.B.act.map_id]
    rw [← Category.assoc (ctx.B.act.map (Groupoid.inv γ₀)), hmid, Category.id_comp]
    simp only [eqToHom_trans_assoc, eqToHom_trans]
    rw [hact_gamma]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact Groupoid.comp_inv γ₀
  let uX : ctx.F.functor.obj a₀ ⟶ ctx.X.act.obj (ctx.F.functor.obj a₀) :=
    ctx.F.functor.map u ≫ eqToHom (comm_obj ctx.F a₀)
  have huX : uX ≫ ctx.X.act.map uX ≫ eqToHom (act_inv_obj ctx.X (ctx.F.functor.obj a₀)) =
      𝟙 (ctx.F.functor.obj a₀) := by
    dsimp only [uX]
    rw [ctx.X.act.map_comp, eqToHom_naturality_functor]
    have hc := comm_map ctx.F u
    calc
      (ctx.F.functor.map u ≫ eqToHom (comm_obj ctx.F a₀)) ≫
          (ctx.X.act.map (ctx.F.functor.map u) ≫
            eqToHom (congrArg ctx.X.act.obj (comm_obj ctx.F a₀))) ≫
          eqToHom (act_inv_obj ctx.X (ctx.F.functor.obj a₀))
          = ctx.F.functor.map u ≫
              (eqToHom (comm_obj ctx.F a₀) ≫ ctx.X.act.map (ctx.F.functor.map u)) ≫
              eqToHom (congrArg ctx.X.act.obj (comm_obj ctx.F a₀)) ≫
              eqToHom (act_inv_obj ctx.X (ctx.F.functor.obj a₀)) := by
            simp [Category.assoc]
      _ = ctx.F.functor.map u ≫
            (ctx.F.functor.map (ctx.A.act.map u) ≫ eqToHom (comm_obj ctx.F (ctx.A.act.obj a₀))) ≫
            eqToHom (congrArg ctx.X.act.obj (comm_obj ctx.F a₀)) ≫
            eqToHom (act_inv_obj ctx.X (ctx.F.functor.obj a₀)) := by
            rw [← hc]
      _ = ctx.F.functor.map u ≫ ctx.F.functor.map (ctx.A.act.map u) ≫
            eqToHom (congrArg ctx.F.functor.obj (act_inv_obj ctx.A a₀)) := by
            simp [Category.assoc]
      _ = ctx.F.functor.map (u ≫ ctx.A.act.map u ≫ eqToHom (act_inv_obj ctx.A a₀)) := by
            rw [ctx.F.functor.map_comp, ctx.F.functor.map_comp, eqToHom_naturality_functor]
      _ = 𝟙 (ctx.F.functor.obj a₀) := by
            rw [hu_inv, ctx.F.functor.map_id]
  let y := ctx.G.functor.obj b
  have hy : ctx.Y.act.obj y = y := (comm_obj ctx.G b).symm.trans (congrArg ctx.G.functor.obj hb)
  let f : ctx.p.functor.obj (ctx.F.functor.obj a₀) ⟶ y :=
    eqToHom (ctx.hFG_obj a₀) ≫ ctx.G.functor.map γ₀
  have hf : ctx.p.functor.map uX ≫ eqToHom (comm_obj ctx.p (ctx.F.functor.obj a₀)) ≫
      ctx.Y.act.map f ≫ eqToHom hy = f := by
    dsimp only [uX, f]
    rw [ctx.p.functor.map_comp, eqToHom_naturality_functor, ctx.Y.act.map_comp,
      eqToHom_naturality_functor]
    have hGcomm := comm_map ctx.G γ₀
    calc
      (ctx.p.functor.map (ctx.F.functor.map u) ≫
            eqToHom (congrArg ctx.p.functor.obj (comm_obj ctx.F a₀))) ≫
          eqToHom (comm_obj ctx.p (ctx.F.functor.obj a₀)) ≫
          (eqToHom (congrArg ctx.Y.act.obj (ctx.hFG_obj a₀)) ≫
            ctx.Y.act.map (ctx.G.functor.map γ₀)) ≫
          eqToHom hy
          = (ctx.p.functor.map (ctx.F.functor.map u) ≫ eqToHom (ctx.hFG_obj (ctx.A.act.obj a₀))) ≫
              eqToHom (congrArg ctx.G.functor.obj (comm_obj ctx.i a₀)) ≫
              (eqToHom (comm_obj ctx.G (ctx.i.functor.obj a₀)) ≫
                ctx.Y.act.map (ctx.G.functor.map γ₀)) ≫
              eqToHom hy := by
            simp [Category.assoc]
      _ = (eqToHom (ctx.hFG_obj a₀) ≫ ctx.G.functor.map (ctx.i.functor.map u)) ≫
            eqToHom (congrArg ctx.G.functor.obj (comm_obj ctx.i a₀)) ≫
            (ctx.G.functor.map (ctx.B.act.map γ₀) ≫ eqToHom (comm_obj ctx.G b)) ≫
            eqToHom hy := by
            rw [ctx.hFG_map u, ← hGcomm]
      _ = eqToHom (ctx.hFG_obj a₀) ≫ ctx.G.functor.map (ctx.i.functor.map u) ≫
            ctx.G.functor.map (eqToHom (comm_obj ctx.i a₀)) ≫
            ctx.G.functor.map (ctx.B.act.map γ₀) ≫ ctx.G.functor.map (eqToHom hb) := by
            rw [eqToHom_naturality_functor, eqToHom_naturality_functor]
            simp [Category.assoc]
      _ = eqToHom (ctx.hFG_obj a₀) ≫
            ctx.G.functor.map (ctx.i.functor.map u ≫ eqToHom (comm_obj ctx.i a₀) ≫
              ctx.B.act.map γ₀ ≫ eqToHom hb) := by
            simp only [ctx.G.functor.map_comp]
      _ = eqToHom (ctx.hFG_obj a₀) ≫ ctx.G.functor.map γ₀ := by
            rw [hiu_γ]
  have hres := ctx.hhfp (ctx.F.functor.obj a₀) uX huX y hy f hf
  let x' := Classical.choose hres
  let hx' := Classical.choose (Classical.choose_spec hres)
  let hpx' := Classical.choose (Classical.choose_spec (Classical.choose_spec hres))
  let g := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hres)))
  have hg := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hres)))
  refine ⟨⟨a₀, γ₀, x', hpx', g, hg.1⟩, hx', ?_⟩
  change ctx.F.functor.map u ≫ eqToHom (comm_obj ctx.F a₀) ≫
    ctx.X.act.map g ≫ eqToHom hx' = g
  have h2 : (ctx.F.functor.map u ≫ eqToHom (comm_obj ctx.F a₀)) ≫
      ctx.X.act.map g ≫ eqToHom hx' = g := hg.2
  simpa only [Category.assoc] using h2

private noncomputable def LiftCtx.rangeLift (ctx : LiftCtx) (b : ctx.B.obj)
    (hr : ∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = b) :
    ObjLift ctx.p ctx.i ctx.F ctx.G ctx.hFG_obj b :=
  let a₀ := Classical.choose hr
  let ha₀ : ctx.i.functor.obj a₀ = b := Classical.choose_spec hr
  ⟨a₀, eqToHom ha₀, ctx.F.functor.obj a₀,
    (ctx.hFG_obj a₀).trans (congrArg ctx.G.functor.obj ha₀),
    𝟙 (ctx.F.functor.obj a₀),
    by rw [ctx.p.functor.map_id, Category.id_comp, eqToHom_naturality_functor, eqToHom_trans]⟩

private noncomputable def LiftCtx.repLift (ctx : LiftCtx) (b : ctx.B.obj)
    (hbr : b = orbRep ctx.B b) :
    ObjLift ctx.p ctx.i ctx.F ctx.G ctx.hFG_obj b :=
  let d := ctx.freeLift (orbRep ctx.B b)
  ⟨d.a, d.γ ≫ eqToHom hbr.symm, d.x,
    d.hpx.trans (congrArg ctx.G.functor.obj hbr.symm),
    d.γLift,
    by
      rw [ctx.G.functor.map_comp, eqToHom_naturality_functor, ← Category.assoc, ← d.hpγ,
        Category.assoc, eqToHom_trans]⟩

private noncomputable def LiftCtx.nonrepLift (ctx : LiftCtx) (b : ctx.B.obj)
    (hbr : b ≠ orbRep ctx.B b) :
    ObjLift ctx.p ctx.i ctx.F ctx.G ctx.hFG_obj b :=
  let r := orbRep ctx.B b
  let d := ctx.freeLift r
  let hba : ctx.B.act.obj r = b := orbRep_act_eq ctx.B b hbr
  ⟨ctx.A.act.obj d.a,
    eqToHom (comm_obj ctx.i d.a) ≫ ctx.B.act.map d.γ ≫ eqToHom hba,
    ctx.X.act.obj d.x,
    (comm_obj ctx.p d.x).trans
      ((congrArg ctx.Y.act.obj d.hpx).trans
        ((comm_obj ctx.G r).symm.trans (congrArg ctx.G.functor.obj hba))),
    eqToHom (comm_obj ctx.F d.a) ≫ ctx.X.act.map d.γLift,
    by
      rw [ctx.p.functor.map_comp, eqToHom_naturality_functor, Category.assoc]
      have hpc := comm_map ctx.p d.γLift
      have hGc := comm_map ctx.G d.γ
      rw [ctx.G.functor.map_comp, ctx.G.functor.map_comp, eqToHom_naturality_functor,
        eqToHom_naturality_functor]
      calc
        eqToHom (congrArg ctx.p.functor.obj (comm_obj ctx.F d.a)) ≫
            ctx.p.functor.map (ctx.X.act.map d.γLift) ≫
            eqToHom ((comm_obj ctx.p d.x).trans
              ((congrArg ctx.Y.act.obj d.hpx).trans
                ((comm_obj ctx.G r).symm.trans (congrArg ctx.G.functor.obj hba))))
            = eqToHom (congrArg ctx.p.functor.obj (comm_obj ctx.F d.a)) ≫
                (ctx.p.functor.map (ctx.X.act.map d.γLift) ≫ eqToHom (comm_obj ctx.p d.x)) ≫
                eqToHom (congrArg ctx.Y.act.obj d.hpx) ≫
                eqToHom (comm_obj ctx.G r).symm ≫ eqToHom (congrArg ctx.G.functor.obj hba) := by
              simp [Category.assoc]
        _ = eqToHom (congrArg ctx.p.functor.obj (comm_obj ctx.F d.a)) ≫
              (eqToHom (comm_obj ctx.p (ctx.F.functor.obj d.a)) ≫
                ctx.Y.act.map (ctx.p.functor.map d.γLift)) ≫
              eqToHom (congrArg ctx.Y.act.obj d.hpx) ≫
              eqToHom (comm_obj ctx.G r).symm ≫ eqToHom (congrArg ctx.G.functor.obj hba) := by
              rw [hpc]
        _ = eqToHom (congrArg ctx.p.functor.obj (comm_obj ctx.F d.a)) ≫
              eqToHom (comm_obj ctx.p (ctx.F.functor.obj d.a)) ≫
              ctx.Y.act.map (ctx.p.functor.map d.γLift ≫ eqToHom d.hpx) ≫
              eqToHom (comm_obj ctx.G r).symm ≫ eqToHom (congrArg ctx.G.functor.obj hba) := by
              rw [ctx.Y.act.map_comp, eqToHom_naturality_functor]
              simp [Category.assoc]
        _ = eqToHom (congrArg ctx.p.functor.obj (comm_obj ctx.F d.a)) ≫
              eqToHom (comm_obj ctx.p (ctx.F.functor.obj d.a)) ≫
              ctx.Y.act.map (eqToHom (ctx.hFG_obj d.a) ≫ ctx.G.functor.map d.γ) ≫
              eqToHom (comm_obj ctx.G r).symm ≫ eqToHom (congrArg ctx.G.functor.obj hba) := by
              rw [d.hpγ]
        _ = eqToHom (ctx.hFG_obj (ctx.A.act.obj d.a)) ≫
              eqToHom (congrArg ctx.G.functor.obj (comm_obj ctx.i d.a)) ≫
              (eqToHom (comm_obj ctx.G (ctx.i.functor.obj d.a)) ≫
                ctx.Y.act.map (ctx.G.functor.map d.γ)) ≫
              eqToHom (comm_obj ctx.G r).symm ≫ eqToHom (congrArg ctx.G.functor.obj hba) := by
              rw [ctx.Y.act.map_comp, eqToHom_naturality_functor]
              simp [Category.assoc]
        _ = eqToHom (ctx.hFG_obj (ctx.A.act.obj d.a)) ≫
              eqToHom (congrArg ctx.G.functor.obj (comm_obj ctx.i d.a)) ≫
              ctx.G.functor.map (ctx.B.act.map d.γ) ≫
              eqToHom (congrArg ctx.G.functor.obj hba) := by
              rw [← hGc]
              simp [Category.assoc]⟩

private noncomputable def LiftCtx.data (ctx : LiftCtx) (b : ctx.B.obj) :
    ObjLift ctx.p ctx.i ctx.F ctx.G ctx.hFG_obj b :=
  if hr : ∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = b then
    ctx.rangeLift b hr
  else if hfix : ctx.B.act.obj b = b then
    (ctx.fixLift b hfix).1
  else if hbr : b = orbRep ctx.B b then
    ctx.repLift b hbr
  else
    ctx.nonrepLift b hbr

private lemma LiftCtx.data_range (ctx : LiftCtx) {b : ctx.B.obj}
    (hr : ∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = b) :
    ctx.data b = ctx.rangeLift b hr := by
  simp only [LiftCtx.data, dif_pos hr]

private lemma LiftCtx.data_fix (ctx : LiftCtx) {b : ctx.B.obj}
    (hr : ¬ (∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = b))
    (hfix : ctx.B.act.obj b = b) :
    ctx.data b = (ctx.fixLift b hfix).1 := by
  simp only [LiftCtx.data, dif_neg hr, dif_pos hfix]

private lemma LiftCtx.data_rep (ctx : LiftCtx) {b : ctx.B.obj}
    (hr : ¬ (∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = b))
    (hfix : ctx.B.act.obj b ≠ b) (hbr : b = orbRep ctx.B b) :
    ctx.data b = ctx.repLift b hbr := by
  simp only [LiftCtx.data, dif_neg hr, dif_neg hfix, dif_pos hbr]

private lemma LiftCtx.data_nonrep (ctx : LiftCtx) {b : ctx.B.obj}
    (hr : ¬ (∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = b))
    (hfix : ctx.B.act.obj b ≠ b) (hbr : b ≠ orbRep ctx.B b) :
    ctx.data b = ctx.nonrepLift b hbr := by
  simp only [LiftCtx.data, dif_neg hr, dif_neg hfix, dif_neg hbr]

private lemma LiftCtx.hx_act (ctx : LiftCtx) (b : ctx.B.obj) :
    (ctx.data (ctx.B.act.obj b)).x = ctx.X.act.obj (ctx.data b).x := by
  by_cases hr : ∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = b
  · have hr' : ∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = ctx.B.act.obj b :=
      (in_range_iff_act ctx.i b).mp hr
    rw [ctx.data_range hr, ctx.data_range hr']
    dsimp only [LiftCtx.rangeLift]
    have ha_eq : Classical.choose hr' = ctx.A.act.obj (Classical.choose hr) := by
      apply ctx.hinj
      rw [Classical.choose_spec hr', comm_obj ctx.i, Classical.choose_spec hr]
    rw [ha_eq, comm_obj ctx.F]
  · have hr' : ¬ (∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = ctx.B.act.obj b) :=
      fun h => hr ((in_range_iff_act ctx.i b).mpr h)
    by_cases hfix : ctx.B.act.obj b = b
    · have h1 : (ctx.data (ctx.B.act.obj b)).x = (ctx.data b).x :=
        congrArg (fun b' => (ctx.data b').x) hfix
      rw [h1, ctx.data_fix hr hfix]
      exact (ctx.fixLift b hfix).2.1.symm
    · have hfix' : ctx.B.act.obj (ctx.B.act.obj b) ≠ ctx.B.act.obj b := by
        intro h
        apply hfix
        rw [act_inv_obj ctx.B b] at h
        exact h.symm
      have hrep : orbRep ctx.B (ctx.B.act.obj b) = orbRep ctx.B b := orbRep_act ctx.B b
      by_cases hbr : b = orbRep ctx.B b
      · have hbr' : ctx.B.act.obj b ≠ orbRep ctx.B (ctx.B.act.obj b) := by
          rw [hrep, ← hbr]
          exact hfix
        rw [ctx.data_rep hr hfix hbr, ctx.data_nonrep hr' hfix' hbr']
        dsimp only [LiftCtx.repLift, LiftCtx.nonrepLift]
        rw [hrep]
      · have hbr' : ctx.B.act.obj b = orbRep ctx.B (ctx.B.act.obj b) := by
          rw [hrep]
          rcases orbRep_eq_or_act ctx.B b with h1 | h2
          · exact False.elim (hbr h1.symm)
          · exact h2.symm
        rw [ctx.data_nonrep hr hfix hbr, ctx.data_rep hr' hfix' hbr']
        dsimp only [LiftCtx.repLift, LiftCtx.nonrepLift]
        rw [hrep]
        exact (act_inv_obj ctx.X (ctx.freeLift (orbRep ctx.B b)).x).symm

private noncomputable def LiftCtx.w (ctx : LiftCtx) (b : ctx.B.obj) :
    ctx.A.act.obj (ctx.data b).a ⟶ (ctx.data (ctx.B.act.obj b)).a :=
  ctx.i.functor.preimage (eqToHom (comm_obj ctx.i (ctx.data b).a) ≫
    ctx.B.act.map (ctx.data b).γ ≫ Groupoid.inv (ctx.data (ctx.B.act.obj b)).γ)

private lemma LiftCtx.hiw (ctx : LiftCtx) (b : ctx.B.obj) :
    ctx.i.functor.map (ctx.w b) =
      eqToHom (comm_obj ctx.i (ctx.data b).a) ≫
        ctx.B.act.map (ctx.data b).γ ≫ Groupoid.inv (ctx.data (ctx.B.act.obj b)).γ :=
  ctx.i.functor.map_preimage _

/-- Abstract equivariance step for any pair of `ObjLift`s at `b` and `ctx.B.act.obj b`. -/
private lemma LiftCtx.hγ_act_general (ctx : LiftCtx) (b : ctx.B.obj)
    (d₁ : ObjLift ctx.p ctx.i ctx.F ctx.G ctx.hFG_obj b)
    (d₂ : ObjLift ctx.p ctx.i ctx.F ctx.G ctx.hFG_obj (ctx.B.act.obj b))
    (hd₁ : ctx.data b = d₁) (hd₂ : ctx.data (ctx.B.act.obj b) = d₂)
    (hstep : ∀ (hx : d₂.x = ctx.X.act.obj d₁.x),
      ctx.F.functor.map (ctx.i.functor.preimage (eqToHom (comm_obj ctx.i d₁.a) ≫
        ctx.B.act.map d₁.γ ≫ Groupoid.inv d₂.γ)) ≫ d₂.γLift ≫ eqToHom hx =
      eqToHom (comm_obj ctx.F d₁.a) ≫ ctx.X.act.map d₁.γLift) :
    ctx.F.functor.map (ctx.w b) ≫ (ctx.data (ctx.B.act.obj b)).γLift ≫ eqToHom (ctx.hx_act b) =
      eqToHom (comm_obj ctx.F (ctx.data b).a) ≫ ctx.X.act.map (ctx.data b).γLift := by
  have hx := ctx.hx_act b
  change ctx.F.functor.map (ctx.i.functor.preimage (eqToHom (comm_obj ctx.i (ctx.data b).a) ≫
    ctx.B.act.map (ctx.data b).γ ≫ Groupoid.inv (ctx.data (ctx.B.act.obj b)).γ)) ≫
    (ctx.data (ctx.B.act.obj b)).γLift ≫ eqToHom hx =
    eqToHom (comm_obj ctx.F (ctx.data b).a) ≫ ctx.X.act.map (ctx.data b).γLift
  revert hx
  rw [hd₁, hd₂]
  exact hstep

private lemma LiftCtx.hγ_act (ctx : LiftCtx) (b : ctx.B.obj) :
    ctx.F.functor.map (ctx.w b) ≫ (ctx.data (ctx.B.act.obj b)).γLift ≫ eqToHom (ctx.hx_act b) =
      eqToHom (comm_obj ctx.F (ctx.data b).a) ≫ ctx.X.act.map (ctx.data b).γLift := by
  by_cases hr : ∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = b
  · have hr' : ∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = ctx.B.act.obj b :=
      (in_range_iff_act ctx.i b).mp hr
    refine ctx.hγ_act_general b (ctx.rangeLift b hr) (ctx.rangeLift (ctx.B.act.obj b) hr')
      (ctx.data_range hr) (ctx.data_range hr') (fun hx => ?_)
    dsimp only [LiftCtx.rangeLift] at hx ⊢
    have ha_eq : ctx.A.act.obj (Classical.choose hr) = Classical.choose hr' := by
      apply ctx.hinj
      rw [comm_obj ctx.i, Classical.choose_spec hr, Classical.choose_spec hr']
    have hpre :
        ctx.i.functor.preimage (eqToHom (comm_obj ctx.i (Classical.choose hr)) ≫
          ctx.B.act.map (eqToHom (Classical.choose_spec hr)) ≫
          Groupoid.inv (eqToHom (Classical.choose_spec hr'))) = eqToHom ha_eq := by
      apply ctx.i.functor.map_injective
      rw [ctx.i.functor.map_preimage, eqToHom_naturality_functor, eqToHom_naturality_functor,
        groupoid_inv_eqToHom]
      simp
    rw [hpre, eqToHom_naturality_functor, ctx.X.act.map_id]
    simp
  · have hr' : ¬ (∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = ctx.B.act.obj b) :=
      fun h => hr ((in_range_iff_act ctx.i b).mpr h)
    by_cases hfix : ctx.B.act.obj b = b
    · have hmain : ∀ (b' : ctx.B.obj) (hb : b' = b)
          (hx' : (ctx.data b').x = ctx.X.act.obj (ctx.data b).x),
          ctx.F.functor.map (ctx.i.functor.preimage (eqToHom (comm_obj ctx.i (ctx.data b).a) ≫
            ctx.B.act.map (ctx.data b).γ ≫ eqToHom (hfix.trans hb.symm) ≫
              Groupoid.inv (ctx.data b').γ)) ≫
            (ctx.data b').γLift ≫ eqToHom hx' =
          eqToHom (comm_obj ctx.F (ctx.data b).a) ≫ ctx.X.act.map (ctx.data b).γLift := by
        intro b' hb hx'
        subst hb
        have hd : ctx.data b' = (ctx.fixLift b' hfix).1 := ctx.data_fix hr hfix
        revert hx'
        rw [hd]
        intro hx'
        let fl := ctx.fixLift b' hfix
        let u : fl.1.a ⟶ ctx.A.act.obj fl.1.a :=
          ctx.i.functor.preimage (fl.1.γ ≫ eqToHom hfix.symm ≫
            ctx.B.act.map (Groupoid.inv fl.1.γ) ≫ eqToHom (comm_obj ctx.i fl.1.a).symm)
        let w0 : ctx.A.act.obj fl.1.a ⟶ fl.1.a :=
          ctx.i.functor.preimage (eqToHom (comm_obj ctx.i fl.1.a) ≫ ctx.B.act.map fl.1.γ ≫
            eqToHom hfix ≫ Groupoid.inv fl.1.γ)
        have huw : u ≫ w0 = 𝟙 fl.1.a := by
          apply ctx.i.functor.map_injective
          rw [ctx.i.functor.map_comp, ctx.i.functor.map_id,
            ctx.i.functor.map_preimage, ctx.i.functor.map_preimage]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (ctx.B.act.map (Groupoid.inv fl.1.γ)), ← ctx.B.act.map_comp,
            Groupoid.inv_comp, ctx.B.act.map_id]
          simp
        have hw0_inv : w0 = Groupoid.inv u := groupoid_inv_of_comp_eq_id u w0 huw
        have hfl2 : ctx.F.functor.map u ≫ eqToHom (comm_obj ctx.F fl.1.a) ≫
            ctx.X.act.map fl.1.γLift ≫ eqToHom fl.2.1 = fl.1.γLift := fl.2.2
        change ctx.F.functor.map w0 ≫ fl.1.γLift ≫ eqToHom hx' =
          eqToHom (comm_obj ctx.F fl.1.a) ≫ ctx.X.act.map fl.1.γLift
        calc
          ctx.F.functor.map w0 ≫ fl.1.γLift ≫ eqToHom hx'
              = ctx.F.functor.map (Groupoid.inv u) ≫
                  (ctx.F.functor.map u ≫ eqToHom (comm_obj ctx.F fl.1.a) ≫
                    ctx.X.act.map fl.1.γLift ≫ eqToHom fl.2.1) ≫ eqToHom hx' := by
                rw [hw0_inv, hfl2]
          _ = (ctx.F.functor.map (Groupoid.inv u) ≫ ctx.F.functor.map u) ≫
                eqToHom (comm_obj ctx.F fl.1.a) ≫ ctx.X.act.map fl.1.γLift ≫
                  (eqToHom fl.2.1 ≫ eqToHom hx') := by
                simp [Category.assoc]
          _ = eqToHom (comm_obj ctx.F fl.1.a) ≫ ctx.X.act.map fl.1.γLift := by
                rw [← ctx.F.functor.map_comp, Groupoid.inv_comp, ctx.F.functor.map_id,
                  eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
      simpa [LiftCtx.w] using hmain (ctx.B.act.obj b) hfix (ctx.hx_act b)
    · have hfix' : ctx.B.act.obj (ctx.B.act.obj b) ≠ ctx.B.act.obj b := by
        intro h
        apply hfix
        rw [act_inv_obj ctx.B b] at h
        exact h.symm
      have hrep : orbRep ctx.B (ctx.B.act.obj b) = orbRep ctx.B b := orbRep_act ctx.B b
      by_cases hbr : b = orbRep ctx.B b
      · have hbr' : ctx.B.act.obj b ≠ orbRep ctx.B (ctx.B.act.obj b) := by
          rw [hrep, ← hbr]
          exact hfix
        refine ctx.hγ_act_general b (ctx.repLift b hbr)
          (ctx.nonrepLift (ctx.B.act.obj b) hbr')
          (ctx.data_rep hr hfix hbr) (ctx.data_nonrep hr' hfix' hbr') (fun hx => ?_)
        dsimp only [LiftCtx.repLift, LiftCtx.nonrepLift] at hx ⊢
        have hstep : ∀ (r' : ctx.B.obj) (hrr : r' = orbRep ctx.B b)
            (hba : ctx.B.act.obj r' = ctx.B.act.obj b)
            (hx' : ctx.X.act.obj (ctx.freeLift r').x =
              ctx.X.act.obj (ctx.freeLift (orbRep ctx.B b)).x),
            ctx.F.functor.map (ctx.i.functor.preimage
              (eqToHom (comm_obj ctx.i (ctx.freeLift (orbRep ctx.B b)).a) ≫
                ctx.B.act.map ((ctx.freeLift (orbRep ctx.B b)).γ ≫ eqToHom hbr.symm) ≫
                Groupoid.inv (eqToHom (comm_obj ctx.i (ctx.freeLift r').a) ≫
                  ctx.B.act.map (ctx.freeLift r').γ ≫ eqToHom hba))) ≫
              (eqToHom (comm_obj ctx.F (ctx.freeLift r').a) ≫
                ctx.X.act.map (ctx.freeLift r').γLift) ≫ eqToHom hx' =
            eqToHom (comm_obj ctx.F (ctx.freeLift (orbRep ctx.B b)).a) ≫
              ctx.X.act.map (ctx.freeLift (orbRep ctx.B b)).γLift := by
          intro r' hrr hba hx'
          subst hrr
          have hpre :
              ctx.i.functor.preimage
                (eqToHom (comm_obj ctx.i (ctx.freeLift (orbRep ctx.B b)).a) ≫
                  ctx.B.act.map ((ctx.freeLift (orbRep ctx.B b)).γ ≫ eqToHom hbr.symm) ≫
                  Groupoid.inv (eqToHom (comm_obj ctx.i (ctx.freeLift (orbRep ctx.B b)).a) ≫
                    ctx.B.act.map (ctx.freeLift (orbRep ctx.B b)).γ ≫ eqToHom hba)) =
              𝟙 (ctx.A.act.obj (ctx.freeLift (orbRep ctx.B b)).a) := by
            apply ctx.i.functor.map_injective
            rw [ctx.i.functor.map_preimage, ctx.i.functor.map_id, ctx.B.act.map_comp,
              eqToHom_naturality_functor, groupoid_inv_comp_eq, groupoid_inv_comp_eq,
              groupoid_inv_eqToHom, groupoid_inv_eqToHom, ← groupoid_map_inv]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            rw [← Category.assoc (ctx.B.act.map (ctx.freeLift (orbRep ctx.B b)).γ),
              ← ctx.B.act.map_comp, Groupoid.comp_inv, ctx.B.act.map_id]
            simp
          rw [hpre, ctx.F.functor.map_id]
          simp
        exact hstep (orbRep ctx.B (ctx.B.act.obj b)) hrep (orbRep_act_eq ctx.B (ctx.B.act.obj b) hbr') hx
      · have hbr' : ctx.B.act.obj b = orbRep ctx.B (ctx.B.act.obj b) := by
          rw [hrep]
          rcases orbRep_eq_or_act ctx.B b with h1 | h2
          · exact False.elim (hbr h1.symm)
          · exact h2.symm
        refine ctx.hγ_act_general b (ctx.nonrepLift b hbr)
          (ctx.repLift (ctx.B.act.obj b) hbr')
          (ctx.data_nonrep hr hfix hbr) (ctx.data_rep hr' hfix' hbr') (fun hx => ?_)
        dsimp only [LiftCtx.repLift, LiftCtx.nonrepLift] at hx ⊢
        have hstep : ∀ (r' : ctx.B.obj) (hrr : r' = orbRep ctx.B b)
            (hbr'' : ctx.B.act.obj b = r')
            (hba : ctx.B.act.obj (orbRep ctx.B b) = b)
            (hx' : (ctx.freeLift r').x =
              ctx.X.act.obj (ctx.X.act.obj (ctx.freeLift (orbRep ctx.B b)).x)),
            ctx.F.functor.map (ctx.i.functor.preimage
              (eqToHom (comm_obj ctx.i (ctx.A.act.obj (ctx.freeLift (orbRep ctx.B b)).a)) ≫
                ctx.B.act.map (eqToHom (comm_obj ctx.i (ctx.freeLift (orbRep ctx.B b)).a) ≫
                  ctx.B.act.map (ctx.freeLift (orbRep ctx.B b)).γ ≫ eqToHom hba) ≫
                Groupoid.inv ((ctx.freeLift r').γ ≫ eqToHom hbr''.symm))) ≫
              (ctx.freeLift r').γLift ≫ eqToHom hx' =
            eqToHom (comm_obj ctx.F (ctx.A.act.obj (ctx.freeLift (orbRep ctx.B b)).a)) ≫
              ctx.X.act.map (eqToHom (comm_obj ctx.F (ctx.freeLift (orbRep ctx.B b)).a) ≫
                ctx.X.act.map (ctx.freeLift (orbRep ctx.B b)).γLift) := by
          intro r' hrr hbr'' hba hx'
          subst hrr
          let d := ctx.freeLift (orbRep ctx.B b)
          have hpre :
              ctx.i.functor.preimage
                (eqToHom (comm_obj ctx.i (ctx.A.act.obj d.a)) ≫
                  ctx.B.act.map (eqToHom (comm_obj ctx.i d.a) ≫
                    ctx.B.act.map d.γ ≫ eqToHom hba) ≫
                  Groupoid.inv (d.γ ≫ eqToHom hbr''.symm)) =
              eqToHom (act_inv_obj ctx.A d.a) := by
            apply ctx.i.functor.map_injective
            rw [ctx.i.functor.map_preimage, eqToHom_naturality_functor,
              ctx.B.act.map_comp, ctx.B.act.map_comp, eqToHom_naturality_functor,
              eqToHom_naturality_functor, groupoid_inv_comp_eq, groupoid_inv_eqToHom]
            have hact2 := act_inv_map ctx.B d.γ
            calc
              eqToHom (comm_obj ctx.i (ctx.A.act.obj d.a)) ≫
                  (eqToHom (congrArg ctx.B.act.obj (comm_obj ctx.i d.a)) ≫
                    ctx.B.act.map (ctx.B.act.map d.γ) ≫ eqToHom (congrArg ctx.B.act.obj hba)) ≫
                  eqToHom hbr'' ≫ Groupoid.inv d.γ
                  = eqToHom (comm_obj ctx.i (ctx.A.act.obj d.a)) ≫
                      eqToHom (congrArg ctx.B.act.obj (comm_obj ctx.i d.a)) ≫
                      (ctx.B.act.map (ctx.B.act.map d.γ) ≫ eqToHom (act_inv_obj ctx.B (orbRep ctx.B b))) ≫
                      Groupoid.inv d.γ := by
                    simp [Category.assoc]
              _ = eqToHom (comm_obj ctx.i (ctx.A.act.obj d.a)) ≫
                    eqToHom (congrArg ctx.B.act.obj (comm_obj ctx.i d.a)) ≫
                    (eqToHom (act_inv_obj ctx.B (ctx.i.functor.obj d.a)) ≫ d.γ) ≫
                    Groupoid.inv d.γ := by
                    rw [hact2]
              _ = eqToHom (congrArg ctx.i.functor.obj (act_inv_obj ctx.A d.a)) := by
                    simp only [Category.assoc, Groupoid.comp_inv, Category.comp_id, eqToHom_trans]
          change ctx.F.functor.map _ ≫ d.γLift ≫ eqToHom hx' =
            eqToHom (comm_obj ctx.F (ctx.A.act.obj d.a)) ≫
              ctx.X.act.map (eqToHom (comm_obj ctx.F d.a) ≫ ctx.X.act.map d.γLift)
          rw [hpre, eqToHom_naturality_functor, ctx.X.act.map_comp, eqToHom_naturality_functor]
          have hactX := act_inv_map ctx.X d.γLift
          calc
            eqToHom (congrArg ctx.F.functor.obj (act_inv_obj ctx.A d.a)) ≫ d.γLift ≫ eqToHom hx'
                = eqToHom (congrArg ctx.F.functor.obj (act_inv_obj ctx.A d.a)) ≫
                    (eqToHom (act_inv_obj ctx.X (ctx.F.functor.obj d.a)).symm ≫
                      ctx.X.act.map (ctx.X.act.map d.γLift) ≫
                      eqToHom (act_inv_obj ctx.X d.x)) ≫ eqToHom hx' := by
                  rw [hactX]
                  simp
            _ = eqToHom (comm_obj ctx.F (ctx.A.act.obj d.a)) ≫
                  eqToHom (congrArg ctx.X.act.obj (comm_obj ctx.F d.a)) ≫
                  ctx.X.act.map (ctx.X.act.map d.γLift) := by
                  simp [Category.assoc]
        exact hstep (orbRep ctx.B (ctx.B.act.obj b)) hrep hbr' (orbRep_act_eq ctx.B b hbr) hx

private noncomputable def LiftCtx.Hfun (ctx : LiftCtx) : ctx.B.obj ⥤ ctx.X.obj where
  obj b := (ctx.data b).x
  map {b₁ b₂} h :=
    Groupoid.inv (ctx.data b₁).γLift ≫
      ctx.F.functor.map
        (ctx.i.functor.preimage ((ctx.data b₁).γ ≫ h ≫ Groupoid.inv (ctx.data b₂).γ)) ≫
      (ctx.data b₂).γLift
  map_id b := by
    have h1 : (ctx.data b).γ ≫ 𝟙 b ≫ Groupoid.inv (ctx.data b).γ =
        𝟙 (ctx.i.functor.obj (ctx.data b).a) := by
      rw [Category.id_comp, Groupoid.comp_inv]
    rw [h1, ctx.i.functor.preimage_id, ctx.F.functor.map_id, Category.id_comp, Groupoid.inv_comp]
  map_comp {b₁ b₂ b₃} h₁ h₂ := by
    have hcomp :
        ctx.i.functor.preimage ((ctx.data b₁).γ ≫ (h₁ ≫ h₂) ≫ Groupoid.inv (ctx.data b₃).γ) =
        ctx.i.functor.preimage ((ctx.data b₁).γ ≫ h₁ ≫ Groupoid.inv (ctx.data b₂).γ) ≫
          ctx.i.functor.preimage ((ctx.data b₂).γ ≫ h₂ ≫ Groupoid.inv (ctx.data b₃).γ) := by
      apply ctx.i.functor.map_injective
      rw [ctx.i.functor.map_comp, ctx.i.functor.map_preimage, ctx.i.functor.map_preimage,
        ctx.i.functor.map_preimage]
      simp only [Category.assoc]
      rw [← Category.assoc (Groupoid.inv (ctx.data b₂).γ) (ctx.data b₂).γ, Groupoid.inv_comp,
        Category.id_comp]
    rw [hcomp, ctx.F.functor.map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (ctx.data b₂).γLift (Groupoid.inv (ctx.data b₂).γLift),
      Groupoid.comp_inv, Category.id_comp]

private noncomputable def LiftCtx.H (ctx : LiftCtx) : Z2Functor ctx.B ctx.X where
  functor := ctx.Hfun
  comm := by
    refine Functor.ext ctx.hx_act (fun b₁ b₂ h => ?_)
    change ctx.Hfun.map (ctx.B.act.map h) =
      eqToHom (ctx.hx_act b₁) ≫ ctx.X.act.map (ctx.Hfun.map h) ≫ eqToHom (ctx.hx_act b₂).symm
    let k := ctx.i.functor.preimage ((ctx.data b₁).γ ≫ h ≫ Groupoid.inv (ctx.data b₂).γ)
    have hik : ctx.i.functor.map k = (ctx.data b₁).γ ≫ h ≫ Groupoid.inv (ctx.data b₂).γ :=
      ctx.i.functor.map_preimage _
    have hpre :
        ctx.i.functor.preimage ((ctx.data (ctx.B.act.obj b₁)).γ ≫ ctx.B.act.map h ≫
          Groupoid.inv (ctx.data (ctx.B.act.obj b₂)).γ) =
        Groupoid.inv (ctx.w b₁) ≫ ctx.A.act.map k ≫ ctx.w b₂ := by
      apply ctx.i.functor.map_injective
      rw [ctx.i.functor.map_preimage, ctx.i.functor.map_comp, ctx.i.functor.map_comp,
        groupoid_map_inv, ctx.hiw b₁, ctx.hiw b₂]
      have hic := comm_map ctx.i k
      have hic' : ctx.i.functor.map (ctx.A.act.map k) =
          eqToHom (comm_obj ctx.i (ctx.data b₁).a) ≫ ctx.B.act.map (ctx.i.functor.map k) ≫
            eqToHom (comm_obj ctx.i (ctx.data b₂).a).symm := by
        calc
          ctx.i.functor.map (ctx.A.act.map k)
              = (ctx.i.functor.map (ctx.A.act.map k) ≫
                  eqToHom (comm_obj ctx.i (ctx.data b₂).a)) ≫
                  eqToHom (comm_obj ctx.i (ctx.data b₂).a).symm := by simp [Category.assoc]
          _ = eqToHom (comm_obj ctx.i (ctx.data b₁).a) ≫ ctx.B.act.map (ctx.i.functor.map k) ≫
                eqToHom (comm_obj ctx.i (ctx.data b₂).a).symm := by rw [hic, Category.assoc]
      rw [hic', hik, ctx.B.act.map_comp, ctx.B.act.map_comp, groupoid_map_inv,
        groupoid_inv_comp_eq, groupoid_inv_comp_eq, groupoid_inv_eqToHom]
      have hinv_inv :
          Groupoid.inv (Groupoid.inv (ctx.data (ctx.B.act.obj b₁)).γ) =
            (ctx.data (ctx.B.act.obj b₁)).γ :=
        (groupoid_inv_of_comp_eq_id _ _ (Groupoid.inv_comp _)).symm
      rw [hinv_inv]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (Groupoid.inv (ctx.B.act.map (ctx.data b₁).γ))
          (ctx.B.act.map (ctx.data b₁).γ),
        Groupoid.inv_comp, Category.id_comp]
      rw [← Category.assoc (Groupoid.inv (ctx.B.act.map (ctx.data b₂).γ))
          (ctx.B.act.map (ctx.data b₂).γ),
        Groupoid.inv_comp, Category.id_comp]
    have hγ_inv₁ :
        Groupoid.inv (ctx.data (ctx.B.act.obj b₁)).γLift ≫
          ctx.F.functor.map (Groupoid.inv (ctx.w b₁)) ≫
          eqToHom (comm_obj ctx.F (ctx.data b₁).a) =
        eqToHom (ctx.hx_act b₁) ≫ ctx.X.act.map (Groupoid.inv (ctx.data b₁).γLift) := by
      have h1 := congrArg Groupoid.inv (ctx.hγ_act b₁)
      rw [groupoid_inv_comp_eq, groupoid_inv_comp_eq, groupoid_inv_comp_eq,
        groupoid_inv_eqToHom, groupoid_inv_eqToHom, ← groupoid_map_inv, ← groupoid_map_inv] at h1
      simp only [Category.assoc] at h1
      calc
        Groupoid.inv (ctx.data (ctx.B.act.obj b₁)).γLift ≫
            ctx.F.functor.map (Groupoid.inv (ctx.w b₁)) ≫
            eqToHom (comm_obj ctx.F (ctx.data b₁).a)
            = eqToHom (ctx.hx_act b₁) ≫
                (eqToHom (ctx.hx_act b₁).symm ≫
                  Groupoid.inv (ctx.data (ctx.B.act.obj b₁)).γLift ≫
                  ctx.F.functor.map (Groupoid.inv (ctx.w b₁))) ≫
                eqToHom (comm_obj ctx.F (ctx.data b₁).a) := by
              simp [Category.assoc]
        _ = eqToHom (ctx.hx_act b₁) ≫
              (ctx.X.act.map (Groupoid.inv (ctx.data b₁).γLift) ≫
                eqToHom (comm_obj ctx.F (ctx.data b₁).a).symm) ≫
              eqToHom (comm_obj ctx.F (ctx.data b₁).a) := by
              rw [h1]
        _ = eqToHom (ctx.hx_act b₁) ≫ ctx.X.act.map (Groupoid.inv (ctx.data b₁).γLift) := by
              simp [Category.assoc]
    have hγ₂ :
        eqToHom (comm_obj ctx.F (ctx.data b₂).a).symm ≫ ctx.F.functor.map (ctx.w b₂) ≫
          (ctx.data (ctx.B.act.obj b₂)).γLift =
        ctx.X.act.map (ctx.data b₂).γLift ≫ eqToHom (ctx.hx_act b₂).symm := by
      calc
        eqToHom (comm_obj ctx.F (ctx.data b₂).a).symm ≫ ctx.F.functor.map (ctx.w b₂) ≫
            (ctx.data (ctx.B.act.obj b₂)).γLift
            = eqToHom (comm_obj ctx.F (ctx.data b₂).a).symm ≫
                (ctx.F.functor.map (ctx.w b₂) ≫
                  (ctx.data (ctx.B.act.obj b₂)).γLift ≫ eqToHom (ctx.hx_act b₂)) ≫
                eqToHom (ctx.hx_act b₂).symm := by
              simp [Category.assoc]
        _ = eqToHom (comm_obj ctx.F (ctx.data b₂).a).symm ≫
              (eqToHom (comm_obj ctx.F (ctx.data b₂).a) ≫
                ctx.X.act.map (ctx.data b₂).γLift) ≫
              eqToHom (ctx.hx_act b₂).symm := by
              rw [ctx.hγ_act b₂]
        _ = ctx.X.act.map (ctx.data b₂).γLift ≫ eqToHom (ctx.hx_act b₂).symm := by
              simp [Category.assoc]
    have hFc := comm_map ctx.F k
    dsimp only [LiftCtx.Hfun]
    calc
      Groupoid.inv (ctx.data (ctx.B.act.obj b₁)).γLift ≫
          ctx.F.functor.map (ctx.i.functor.preimage ((ctx.data (ctx.B.act.obj b₁)).γ ≫
            ctx.B.act.map h ≫ Groupoid.inv (ctx.data (ctx.B.act.obj b₂)).γ)) ≫
          (ctx.data (ctx.B.act.obj b₂)).γLift
          = Groupoid.inv (ctx.data (ctx.B.act.obj b₁)).γLift ≫
              ctx.F.functor.map (Groupoid.inv (ctx.w b₁) ≫ ctx.A.act.map k ≫ ctx.w b₂) ≫
              (ctx.data (ctx.B.act.obj b₂)).γLift := by
            rw [hpre]
      _ = Groupoid.inv (ctx.data (ctx.B.act.obj b₁)).γLift ≫
            ctx.F.functor.map (Groupoid.inv (ctx.w b₁)) ≫
            (ctx.F.functor.map (ctx.A.act.map k) ≫ eqToHom (comm_obj ctx.F (ctx.data b₂).a)) ≫
            (eqToHom (comm_obj ctx.F (ctx.data b₂).a).symm ≫ ctx.F.functor.map (ctx.w b₂) ≫
              (ctx.data (ctx.B.act.obj b₂)).γLift) := by
            rw [ctx.F.functor.map_comp, ctx.F.functor.map_comp]
            simp [Category.assoc]
      _ = (Groupoid.inv (ctx.data (ctx.B.act.obj b₁)).γLift ≫
            ctx.F.functor.map (Groupoid.inv (ctx.w b₁)) ≫
            eqToHom (comm_obj ctx.F (ctx.data b₁).a)) ≫
            ctx.X.act.map (ctx.F.functor.map k) ≫
            (ctx.X.act.map (ctx.data b₂).γLift ≫ eqToHom (ctx.hx_act b₂).symm) := by
            rw [hFc, hγ₂]
            simp [Category.assoc]
      _ = eqToHom (ctx.hx_act b₁) ≫ ctx.X.act.map (Groupoid.inv (ctx.data b₁).γLift) ≫
            ctx.X.act.map (ctx.F.functor.map k) ≫ ctx.X.act.map (ctx.data b₂).γLift ≫
            eqToHom (ctx.hx_act b₂).symm := by
            rw [hγ_inv₁]
            simp [Category.assoc]
      _ = eqToHom (ctx.hx_act b₁) ≫
            ctx.X.act.map (Groupoid.inv (ctx.data b₁).γLift ≫ ctx.F.functor.map k ≫
              (ctx.data b₂).γLift) ≫
            eqToHom (ctx.hx_act b₂).symm := by
            simp only [ctx.X.act.map_comp, Category.assoc]

private lemma LiftCtx.i_comp_H (ctx : LiftCtx) : ctx.i.comp ctx.H = ctx.F := by
  apply z2Functor_ext
  have hobj : ∀ a : ctx.A.obj, ctx.H.functor.obj (ctx.i.functor.obj a) = ctx.F.functor.obj a := by
    intro a
    have hr : ∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = ctx.i.functor.obj a := ⟨a, rfl⟩
    change (ctx.data (ctx.i.functor.obj a)).x = ctx.F.functor.obj a
    rw [ctx.data_range hr]
    dsimp only [LiftCtx.rangeLift]
    have ha : Classical.choose hr = a := ctx.hinj (Classical.choose_spec hr)
    rw [ha]
  refine Functor.ext hobj (fun a₁ a₂ m => ?_)
  have hr₁ : ∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = ctx.i.functor.obj a₁ := ⟨a₁, rfl⟩
  have hr₂ : ∃ a₀ : ctx.A.obj, ctx.i.functor.obj a₀ = ctx.i.functor.obj a₂ := ⟨a₂, rfl⟩
  have ha₁ : Classical.choose hr₁ = a₁ := ctx.hinj (Classical.choose_spec hr₁)
  have ha₂ : Classical.choose hr₂ = a₂ := ctx.hinj (Classical.choose_spec hr₂)
  have hd₁ : ctx.data (ctx.i.functor.obj a₁) = ctx.rangeLift (ctx.i.functor.obj a₁) hr₁ :=
    ctx.data_range hr₁
  have hd₂ : ctx.data (ctx.i.functor.obj a₂) = ctx.rangeLift (ctx.i.functor.obj a₂) hr₂ :=
    ctx.data_range hr₂
  have hobj₁ : (ctx.data (ctx.i.functor.obj a₁)).x = ctx.F.functor.obj a₁ := hobj a₁
  have hobj₂ : (ctx.data (ctx.i.functor.obj a₂)).x = ctx.F.functor.obj a₂ := hobj a₂
  change Groupoid.inv (ctx.data (ctx.i.functor.obj a₁)).γLift ≫
      ctx.F.functor.map (ctx.i.functor.preimage ((ctx.data (ctx.i.functor.obj a₁)).γ ≫
        ctx.i.functor.map m ≫ Groupoid.inv (ctx.data (ctx.i.functor.obj a₂)).γ)) ≫
      (ctx.data (ctx.i.functor.obj a₂)).γLift =
    eqToHom hobj₁ ≫ ctx.F.functor.map m ≫ eqToHom hobj₂.symm
  revert hobj₁ hobj₂
  rw [hd₁, hd₂]
  intro hobj₁ hobj₂
  dsimp only [LiftCtx.rangeLift] at hobj₁ hobj₂ ⊢
  have hpre :
      ctx.i.functor.preimage (eqToHom (Classical.choose_spec hr₁) ≫
        ctx.i.functor.map m ≫ Groupoid.inv (eqToHom (Classical.choose_spec hr₂))) =
      eqToHom ha₁ ≫ m ≫ eqToHom ha₂.symm := by
    apply ctx.i.functor.map_injective
    rw [ctx.i.functor.map_preimage, ctx.i.functor.map_comp, ctx.i.functor.map_comp,
      eqToHom_naturality_functor, eqToHom_naturality_functor, groupoid_inv_eqToHom]
  rw [hpre, ctx.F.functor.map_comp, ctx.F.functor.map_comp,
    eqToHom_naturality_functor, eqToHom_naturality_functor]
  simp

private lemma LiftCtx.H_comp_p (ctx : LiftCtx) : ctx.H.comp ctx.p = ctx.G := by
  apply z2Functor_ext
  refine Functor.ext (fun b => (ctx.data b).hpx) (fun b₁ b₂ h => ?_)
  change ctx.p.functor.map (ctx.Hfun.map h) =
    eqToHom (ctx.data b₁).hpx ≫ ctx.G.functor.map h ≫ eqToHom (ctx.data b₂).hpx.symm
  let k := ctx.i.functor.preimage ((ctx.data b₁).γ ≫ h ≫ Groupoid.inv (ctx.data b₂).γ)
  have hik : ctx.i.functor.map k = (ctx.data b₁).γ ≫ h ≫ Groupoid.inv (ctx.data b₂).γ :=
    ctx.i.functor.map_preimage _
  have hpγ₁_inv :
      ctx.p.functor.map (Groupoid.inv (ctx.data b₁).γLift) ≫
        eqToHom (ctx.hFG_obj (ctx.data b₁).a) =
      eqToHom (ctx.data b₁).hpx ≫ ctx.G.functor.map (Groupoid.inv (ctx.data b₁).γ) := by
    have h1 := congrArg Groupoid.inv (ctx.data b₁).hpγ
    rw [groupoid_inv_comp_eq, groupoid_inv_comp_eq, groupoid_inv_eqToHom, groupoid_inv_eqToHom,
      ← groupoid_map_inv, ← groupoid_map_inv] at h1
    calc
      ctx.p.functor.map (Groupoid.inv (ctx.data b₁).γLift) ≫
          eqToHom (ctx.hFG_obj (ctx.data b₁).a)
          = eqToHom (ctx.data b₁).hpx ≫
              (eqToHom (ctx.data b₁).hpx.symm ≫
                ctx.p.functor.map (Groupoid.inv (ctx.data b₁).γLift)) ≫
              eqToHom (ctx.hFG_obj (ctx.data b₁).a) := by
            simp [Category.assoc]
      _ = eqToHom (ctx.data b₁).hpx ≫
            (ctx.G.functor.map (Groupoid.inv (ctx.data b₁).γ) ≫
              eqToHom (ctx.hFG_obj (ctx.data b₁).a).symm) ≫
            eqToHom (ctx.hFG_obj (ctx.data b₁).a) := by
            rw [h1]
      _ = eqToHom (ctx.data b₁).hpx ≫ ctx.G.functor.map (Groupoid.inv (ctx.data b₁).γ) := by
            simp [Category.assoc]
  dsimp only [LiftCtx.Hfun]
  calc
    ctx.p.functor.map (Groupoid.inv (ctx.data b₁).γLift ≫ ctx.F.functor.map k ≫
        (ctx.data b₂).γLift)
        = ctx.p.functor.map (Groupoid.inv (ctx.data b₁).γLift) ≫
            (ctx.p.functor.map (ctx.F.functor.map k) ≫ eqToHom (ctx.hFG_obj (ctx.data b₂).a)) ≫
            eqToHom (ctx.hFG_obj (ctx.data b₂).a).symm ≫
            (ctx.p.functor.map (ctx.data b₂).γLift ≫ eqToHom (ctx.data b₂).hpx) ≫
            eqToHom (ctx.data b₂).hpx.symm := by
          rw [ctx.p.functor.map_comp, ctx.p.functor.map_comp]
          simp [Category.assoc]
    _ = (ctx.p.functor.map (Groupoid.inv (ctx.data b₁).γLift) ≫
          eqToHom (ctx.hFG_obj (ctx.data b₁).a)) ≫
          ctx.G.functor.map (ctx.i.functor.map k) ≫
          ctx.G.functor.map (ctx.data b₂).γ ≫ eqToHom (ctx.data b₂).hpx.symm := by
          rw [ctx.hFG_map k, (ctx.data b₂).hpγ]
          simp [Category.assoc]
    _ = eqToHom (ctx.data b₁).hpx ≫ ctx.G.functor.map (Groupoid.inv (ctx.data b₁).γ) ≫
          ctx.G.functor.map ((ctx.data b₁).γ ≫ h ≫ Groupoid.inv (ctx.data b₂).γ) ≫
          ctx.G.functor.map (ctx.data b₂).γ ≫ eqToHom (ctx.data b₂).hpx.symm := by
          rw [hpγ₁_inv, hik]
          simp [Category.assoc]
    _ = eqToHom (ctx.data b₁).hpx ≫ ctx.G.functor.map h ≫ eqToHom (ctx.data b₂).hpx.symm := by
          have hGcomp :
              ctx.G.functor.map (Groupoid.inv (ctx.data b₁).γ) ≫
                ctx.G.functor.map ((ctx.data b₁).γ ≫ h ≫ Groupoid.inv (ctx.data b₂).γ) ≫
                ctx.G.functor.map (ctx.data b₂).γ =
              ctx.G.functor.map h := by
            rw [← ctx.G.functor.map_comp, ← ctx.G.functor.map_comp]
            simp only [Category.assoc, Groupoid.inv_comp, Category.comp_id]
            rw [← Category.assoc (Groupoid.inv (ctx.data b₁).γ), Groupoid.inv_comp, Category.id_comp]
          rw [← Category.assoc (ctx.G.functor.map (Groupoid.inv (ctx.data b₁).γ)),
            ← Category.assoc (ctx.G.functor.map (Groupoid.inv (ctx.data b₁).γ) ≫ _),
            Category.assoc (ctx.G.functor.map (Groupoid.inv (ctx.data b₁).γ)),
            hGcomp]

lemma injFib_of_isofib_hfp {X Y : Z2Groupoid} (p : Z2Functor X Y)
    (hiso : IsIsofibration p.functor) (hhfp : HasHomotopyFixedPointLifting p) :
    IsInjectiveFibration p := by
  intro A B i hi F G hFG
  let ctx : LiftCtx :=
    { A := A, B := B, X := X, Y := Y, p := p, i := i, F := F, G := G
      hiso := hiso, hhfp := hhfp, hinj := hi.1, heq := hi.2, hFG := hFG }
  exact ⟨ctx.H, ctx.i_comp_H, ctx.H_comp_p⟩

end Converse

/-! ### Part 2 combined and Part 3 separation -/

lemma part2 {X Y : Z2Groupoid} (p : Z2Functor X Y) :
    IsInjectiveFibration p ↔
      (IsIsofibration p.functor ∧ HasHomotopyFixedPointLifting p) :=
  ⟨fun hp => ⟨isofib_of_injFib p hp, hfp_of_injFib p hp⟩,
   fun ⟨hiso, hhfp⟩ => injFib_of_isofib_hfp p hiso hhfp⟩

lemma part3 :
    ∃ (X Y : Z2Groupoid) (p : Z2Functor X Y),
      IsIsofibration p.functor ∧ p.functor.IsEquivalence ∧ ¬ IsInjectiveFibration p := by
  let p : Z2Functor z2IndBool z2Unit :=
    { functor :=
        { obj := fun _ => ⟨()⟩
          map := fun _ => ()
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      comm := Functor.ext (fun _ => rfl) (fun _ _ _ => rfl) }
  refine ⟨z2IndBool, z2Unit, p, ?_, ?_, ?_⟩
  · intro x y' _
    refine ⟨x, ?_, (), rfl⟩
    cases y' with
    | mk u =>
      cases u
      rfl
  · let e : CategoryTheory.Equivalence (IndObj Bool) (IndObj Unit) :=
      CategoryTheory.Equivalence.mk p.functor
        { obj := fun _ => ⟨false⟩
          map := fun _ => ()
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
        (NatIso.ofComponents (fun _ => ⟨(), (), rfl, rfl⟩) (fun _ => rfl))
        (NatIso.ofComponents (fun _ => ⟨(), (), rfl, rfl⟩) (fun _ => rfl))
    exact e.isEquivalence_functor
  · intro hp
    have hhfp : HasHomotopyFixedPointLifting p := ((part2 p).mp hp).2
    obtain ⟨x', hx', _, _, _, _⟩ := hhfp ⟨false⟩ () rfl ⟨()⟩ rfl () rfl
    cases x' with
    | mk v =>
      cases v <;> cases hx'

end OMA.P_mo_113957

theorem OMA.solution : type_of% @OMA.S_mo_113957.main :=
  ⟨OMA.P_mo_113957.part1, fun p => OMA.P_mo_113957.part2 p, OMA.P_mo_113957.part3⟩
