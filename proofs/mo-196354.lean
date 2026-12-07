import OMAStatements.S_mo_196354

/-!
# Disproof of MathOverflow 196354: Equivariant model structure on `G-Gpd`

We refute Guillou's cellularity condition (Definition 3.7) for the fixed-point functors on
`G-Gpd = [BG, Gpd]` endowed with the natural (canonical) model structure on small groupoids `Gpd`.

Take the cyclic group `G = C₂` of order `2`, the full subgroup `H = ⊤`, and the trivial subgroup
`K = ⊥`. Let `BC₂` be the one-object groupoid delooping `C₂` and `PtGrpd` the terminal one-object
groupoid; the unique functor `collapse : BC₂ ⟶ PtGrpd` is bijective on objects and has the left
lifting property against every acyclic fibration (since acyclic fibrations are faithful), so it is
a cofibration in the natural model structure on `Gpd`.

In `C₂-Gpd`, consider the pushout of the free orbit cofibration
`1 × collapse : C₂ × BC₂ ⟶ C₂ × PtGrpd` along the equivariant fold map `C₂ × BC₂ ⟶ BC₂` onto
`BC₂` with trivial `C₂`-action. Its pushout in `C₂-Gpd` is `PtGrpd` with trivial `C₂`-action,
because `1 × collapse` kills the nontrivial automorphism on each copy of `BC₂`. Passing to strict
`C₂`-fixed points sends both free orbits `C₂ × BC₂` and `C₂ × PtGrpd` to the empty groupoid while
fixing the trivial `C₂`-groupoids `BC₂` and `PtGrpd`. If `(-)^{C₂}` preserved this pushout, the
map `BC₂^{C₂} ⟶ PtGrpd^{C₂}` would admit a retraction and hence be faithful, contradicting that
`BC₂` has a nontrivial automorphism of order `2` whereas `PtGrpd` has only an identity morphism.
-/

namespace Mo196354Proof

open CategoryTheory Opposite OMA.S_mo_196354

private abbrev pt (M : Type) [Group M] : (SingleObj M)ᵒᵖ :=
  op (SingleObj.star M)

private abbrev actHom {M : Type} [Group M] (m : M) : pt M ⟶ pt M :=
  Quiver.Hom.op (show SingleObj.star M ⟶ SingleObj.star M from m)

private lemma pt_eq {M : Type} [Group M] (u : (SingleObj M)ᵒᵖ) : u = pt M := by
  induction u using Opposite.rec with
  | op x => cases x; rfl

private lemma actHom_one (M : Type) [Group M] : actHom (1 : M) = 𝟙 (pt M) := rfl

private lemma actHom_mul {M : Type} [Group M] (m₁ m₂ : M) :
    actHom (m₁ * m₂) = actHom m₁ ≫ actHom m₂ := by
  rw [actHom, actHom, actHom, ← op_comp, SingleObj.comp_as_mul]

private lemma grpd_congr_obj {A B : Grpd.{0, 0}} {f g : A ⟶ B} (h : f = g) (a : A) :
    f.obj a = g.obj a :=
  Functor.congr_obj h a

private lemma grpd_congr_hom {A B : Grpd.{0, 0}} {f g : A ⟶ B} (h : f = g) {a b : A}
    (φ : a ⟶ b) :
    f.map φ = eqToHom (grpd_congr_obj h a) ≫ g.map φ ≫ eqToHom (grpd_congr_obj h b).symm := by
  subst h
  simp

private lemma grpd_ext {A B : Grpd.{0, 0}} {f g : A ⟶ B}
    (hobj : ∀ a : A, f.obj a = g.obj a)
    (hmap : ∀ {a b : A} (φ : a ⟶ b),
      f.map φ = eqToHom (hobj a) ≫ g.map φ ≫ eqToHom (hobj b).symm) :
    f = g :=
  CategoryTheory.Functor.ext hobj (fun _ _ φ => hmap φ)

private lemma eqToHom_conj_refl {C : Type} [Category C] {x y : C} (f g : x ⟶ y)
    (h : f = g) : f = eqToHom (rfl : x = x) ≫ g ≫ eqToHom (rfl : y = y) := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact h

private lemma eqToHom_conj_refl_lhs {C : Type} [Category C] {x y : C} (f : x ⟶ y) :
    eqToHom (rfl : x = x) ≫ f ≫ eqToHom (rfl : y = y) = f := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma unit_hom_eq_id (φ : SingleObj.star Unit ⟶ SingleObj.star Unit) :
    φ = 𝟙 (SingleObj.star Unit) :=
  @Subsingleton.elim Unit _ φ (1 : Unit)

private def InvObj {M : Type} [Group M] (W : GGrpd M) : Type :=
  { x : W.obj (pt M) // ∀ m : M, (W.map (actHom m)).obj x = x }

private def InvHom {M : Type} [Group M] {W : GGrpd M} (x y : InvObj W) : Type :=
  { φ : x.1 ⟶ y.1 //
    ∀ m : M, eqToHom (x.2 m).symm ≫ (W.map (actHom m)).map φ ≫ eqToHom (y.2 m) = φ }

private lemma invHom_ext {M : Type} [Group M] {W : GGrpd M} {x y : InvObj W}
    {φ ψ : InvHom x y} (h : φ.1 = ψ.1) : φ = ψ :=
  Subtype.ext h

private instance invGroupoid {M : Type} [Group M] (W : GGrpd M) : Groupoid (InvObj W) where
  Hom x y := InvHom x y
  id x := ⟨𝟙 x.1, fun _ => by simp⟩
  comp {x y z} φ ψ := ⟨φ.1 ≫ ψ.1, fun m => by
    have hstep :
        eqToHom (x.2 m).symm ≫ (W.map (actHom m)).map (φ.1 ≫ ψ.1) ≫ eqToHom (z.2 m) =
          (eqToHom (x.2 m).symm ≫ (W.map (actHom m)).map φ.1 ≫ eqToHom (y.2 m)) ≫
            (eqToHom (y.2 m).symm ≫ (W.map (actHom m)).map ψ.1 ≫ eqToHom (z.2 m)) := by
      simp [Category.assoc]
    rw [hstep, φ.2 m, ψ.2 m]⟩
  id_comp _ := invHom_ext (Category.id_comp _)
  comp_id _ := invHom_ext (Category.comp_id _)
  assoc _ _ _ := invHom_ext (Category.assoc _ _ _)
  inv {x y} φ := ⟨Groupoid.inv φ.1, fun m => by
    have hcomp :
        φ.1 ≫ (eqToHom (y.2 m).symm ≫ (W.map (actHom m)).map (Groupoid.inv φ.1) ≫
          eqToHom (x.2 m)) = 𝟙 x.1 := by
      calc
        φ.1 ≫ (eqToHom (y.2 m).symm ≫ (W.map (actHom m)).map (Groupoid.inv φ.1) ≫
            eqToHom (x.2 m))
            = (eqToHom (x.2 m).symm ≫ (W.map (actHom m)).map φ.1 ≫ eqToHom (y.2 m)) ≫
                (eqToHom (y.2 m).symm ≫ (W.map (actHom m)).map (Groupoid.inv φ.1) ≫
                  eqToHom (x.2 m)) := by rw [φ.2 m]
        _ = eqToHom (x.2 m).symm ≫
              (W.map (actHom m)).map (φ.1 ≫ Groupoid.inv φ.1) ≫ eqToHom (x.2 m) := by
              simp [Category.assoc]
        _ = 𝟙 x.1 := by simp
    calc
      eqToHom (y.2 m).symm ≫ (W.map (actHom m)).map (Groupoid.inv φ.1) ≫ eqToHom (x.2 m)
          = (Groupoid.inv φ.1 ≫ φ.1) ≫
              (eqToHom (y.2 m).symm ≫ (W.map (actHom m)).map (Groupoid.inv φ.1) ≫
                eqToHom (x.2 m)) := by simp
      _ = Groupoid.inv φ.1 ≫
            (φ.1 ≫ (eqToHom (y.2 m).symm ≫ (W.map (actHom m)).map (Groupoid.inv φ.1) ≫
              eqToHom (x.2 m))) := by simp
      _ = Groupoid.inv φ.1 := by rw [hcomp, Category.comp_id]⟩
  inv_comp _ := invHom_ext (Groupoid.inv_comp _)
  comp_inv _ := invHom_ext (Groupoid.comp_inv _)

private lemma inv_eqToHom_conj_val {M : Type} [Group M] {W : GGrpd M}
    {x₁ x₂ y₁ y₂ : InvObj W} (hx : x₁ = x₂) (hy : y₁ = y₂) (f : x₂ ⟶ y₂) :
    (eqToHom hx ≫ f ≫ eqToHom hy.symm).1 =
      eqToHom (congrArg Subtype.val hx) ≫ f.1 ≫ eqToHom (congrArg Subtype.val hy).symm := by
  subst hx; subst hy
  rfl

private def invForget {M : Type} [Group M] (W : GGrpd M) :
    Grpd.of (InvObj W) ⟶ W.obj (pt M) where
  obj x := x.1
  map φ := φ.1

private def invariantsMap {M : Type} [Group M] {W₁ W₂ : GGrpd M} (η : W₁ ⟶ W₂) :
    Grpd.of (InvObj W₁) ⟶ Grpd.of (InvObj W₂) where
  obj x := ⟨(η.app (pt M)).obj x.1, fun m => by
    have hnat : (η.app (pt M)).obj ((W₁.map (actHom m)).obj x.1) =
        (W₂.map (actHom m)).obj ((η.app (pt M)).obj x.1) :=
      grpd_congr_obj (η.naturality (actHom m)) x.1
    rw [← hnat, x.2 m]⟩
  map φ := ⟨(η.app (pt M)).map φ.1, fun m => by
    have hnat := grpd_congr_hom (η.naturality (actHom m)) φ.1
    change (η.app (pt M)).map ((W₁.map (actHom m)).map φ.1) =
      eqToHom _ ≫ (W₂.map (actHom m)).map ((η.app (pt M)).map φ.1) ≫ eqToHom _ at hnat
    have hφ := congrArg (fun k => (η.app (pt M)).map k) (φ.2 m)
    simp only [Functor.map_comp, eqToHom_map] at hφ
    rw [hnat] at hφ
    simpa [Category.assoc] using hφ⟩
  map_id x := invHom_ext ((η.app (pt M)).map_id x.1)
  map_comp φ ψ := invHom_ext ((η.app (pt M)).map_comp φ.1 ψ.1)

private def invariants (M : Type) [Group M] : GGrpd M ⥤ Grpd.{0, 0} where
  obj W := Grpd.of (InvObj W)
  map η := invariantsMap η
  map_id _ := grpd_ext (fun _ => rfl) (fun _ => eqToHom_conj_refl _ _ rfl)
  map_comp _ _ := grpd_ext (fun _ => rfl) (fun _ => eqToHom_conj_refl _ _ rfl)

private def toInvariants {M : Type} [Group M] {C : Grpd.{0, 0}} {W : GGrpd M}
    (η : (trivialAction M).obj C ⟶ W) : C ⟶ (invariants M).obj W where
  obj c := ⟨(η.app (pt M)).obj c, fun m =>
    (grpd_congr_obj (η.naturality (actHom m)) c).symm⟩
  map ψ := ⟨(η.app (pt M)).map ψ, fun m => by
    have hnat := grpd_congr_hom (η.naturality (actHom m)) ψ
    change (η.app (pt M)).map ψ =
      eqToHom _ ≫ (W.map (actHom m)).map ((η.app (pt M)).map ψ) ≫ eqToHom _ at hnat
    simpa [Category.assoc] using hnat.symm⟩
  map_id c := invHom_ext ((η.app (pt M)).map_id c)
  map_comp ψ₁ ψ₂ := invHom_ext ((η.app (pt M)).map_comp ψ₁ ψ₂)

private def fromInvariants {M : Type} [Group M] {C : Grpd.{0, 0}} {W : GGrpd M}
    (F : C ⟶ (invariants M).obj W) : (trivialAction M).obj C ⟶ W where
  app _ := F ≫ invForget W
  naturality {u v} φ := by
    rcases pt_eq u with rfl
    rcases pt_eq v with rfl
    refine grpd_ext
      (fun c => ((F.obj c).2 φ.unop).symm)
      (fun {c₁ c₂} ψ => ?_)
    change (F.map ψ).1 =
      eqToHom ((F.obj c₁).2 φ.unop).symm ≫
        (W.map (actHom φ.unop)).map (F.map ψ).1 ≫
        eqToHom ((F.obj c₂).2 φ.unop)
    exact ((F.map ψ).2 φ.unop).symm

private def trivialActionAdj (M : Type) [Group M] : trivialAction M ⊣ invariants M :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := toInvariants
          invFun := fromInvariants
          left_inv := fun _ => by
            ext u : 2
            rcases pt_eq u with rfl
            exact grpd_ext (fun _ => rfl) (fun _ => eqToHom_conj_refl _ _ rfl)
          right_inv := fun _ =>
            grpd_ext (fun _ => rfl) (fun _ => eqToHom_conj_refl _ _ rfl) }
      homEquiv_naturality_left_symm := fun _ _ => by
        ext u : 2
        rcases pt_eq u with rfl
        exact grpd_ext (fun _ => rfl) (fun _ => eqToHom_conj_refl _ _ rfl)
      homEquiv_naturality_right := fun _ _ =>
        grpd_ext (fun _ => rfl) (fun _ => eqToHom_conj_refl _ _ rfl) }

private def FreeObj (G : Type) [Group G] (X : Grpd.{0, 0}) : Type :=
  G × X

private instance freeGroupoid (G : Type) [Group G] (X : Grpd.{0, 0}) :
    Groupoid (FreeObj G X) where
  Hom p q := PLift (p.1 = q.1) × (p.2 ⟶ q.2)
  id p := (⟨rfl⟩, 𝟙 p.2)
  comp φ ψ := (⟨φ.1.down.trans ψ.1.down⟩, φ.2 ≫ ψ.2)
  id_comp φ := Prod.ext rfl (Category.id_comp φ.2)
  comp_id φ := Prod.ext rfl (Category.comp_id φ.2)
  assoc φ ψ χ := Prod.ext rfl (Category.assoc φ.2 ψ.2 χ.2)
  inv φ := (⟨φ.1.down.symm⟩, Groupoid.inv φ.2)
  inv_comp φ := Prod.ext rfl (Groupoid.inv_comp φ.2)
  comp_inv φ := Prod.ext rfl (Groupoid.comp_inv φ.2)

private lemma eqToHom_id_conj {C : Type} [Category C] {x y : C} (h : x = y) :
    𝟙 x = eqToHom h ≫ 𝟙 y ≫ eqToHom h.symm := by
  subst h; simp

private def freeHomMk {G : Type} [Group G] {X : Grpd.{0, 0}} (a : G) {x y : X}
    (φ : x ⟶ y) : (show FreeObj G X from (a, x)) ⟶ (show FreeObj G X from (a, y)) :=
  (⟨rfl⟩, φ)

private lemma freeHomMk_map_congr {G : Type} [Group G] {X B : Grpd.{0, 0}}
    (E : Grpd.of (FreeObj G X) ⟶ B) {a₁ a₂ : G} (ha : a₁ = a₂) {x y : X} (φ : x ⟶ y) :
    E.map (freeHomMk (G := G) (X := X) a₁ φ) =
      eqToHom (congrArg (fun t => E.obj (t, x)) ha) ≫
        E.map (freeHomMk (G := G) (X := X) a₂ φ) ≫
        eqToHom (congrArg (fun t => E.obj (t, y)) ha).symm := by
  subst ha
  simp

private lemma eqToHom_conj_trans {C : Type} [Category C] {x₁ x₂ x₃ y₁ y₂ y₃ : C}
    (hx₁ : x₁ = x₂) (hx₂ : x₂ = x₃) (hy₁ : y₁ = y₂) (hy₂ : y₂ = y₃)
    {f : x₁ ⟶ y₁} {g : x₂ ⟶ y₂} {h : x₃ ⟶ y₃}
    (hfg : f = eqToHom hx₁ ≫ g ≫ eqToHom hy₁.symm)
    (hgh : g = eqToHom hx₂ ≫ h ≫ eqToHom hy₂.symm) :
    f = eqToHom (hx₁.trans hx₂) ≫ h ≫ eqToHom (hy₁.trans hy₂).symm := by
  subst hx₁; subst hx₂; subst hy₁; subst hy₂
  simpa using hfg.trans (by simpa using hgh)

private lemma free_eqToHom_conj_snd {G : Type} [Group G] {X : Grpd.{0, 0}}
    {p₁ p₂ q₁ q₂ : FreeObj G X} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (hp2 : p₁.2 = p₂.2) (hq2 : q₁.2 = q₂.2) (φ : p₂ ⟶ q₂) :
    (eqToHom hp ≫ φ ≫ eqToHom hq.symm).2 =
      eqToHom hp2 ≫ φ.2 ≫ eqToHom hq2.symm := by
  subst hp; subst hq; rfl

private lemma eqToHom_cancel_conj {C : Type} [Category C] {x₁ x₂ y₁ y₂ : C}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (f : x₂ ⟶ y₂) :
    eqToHom hx.symm ≫ (eqToHom hx ≫ f ≫ eqToHom hy.symm) ≫ eqToHom hy = f := by
  subst hx; subst hy
  simp

private lemma free_hom_ext {G : Type} [Group G] {X : Grpd.{0, 0}}
    {p q : FreeObj G X} {φ ψ : p ⟶ q} (h : φ.2 = ψ.2) : φ = ψ :=
  Prod.ext (Subsingleton.elim _ _) h

private def freeTranslate {G : Type} [Group G] (X : Grpd.{0, 0}) (g : G) :
    Grpd.of (FreeObj G X) ⟶ Grpd.of (FreeObj G X) where
  obj p := (g⁻¹ * p.1, p.2)
  map φ := (⟨congrArg (g⁻¹ * ·) φ.1.down⟩, φ.2)
  map_id _ := rfl
  map_comp _ _ := rfl

private def freeAction (G : Type) [Group G] (X : Grpd.{0, 0}) : GGrpd G where
  obj _ := Grpd.of (FreeObj G X)
  map φ := freeTranslate X φ.unop
  map_id _ := by
    have hobj : ∀ p : FreeObj G X, ((1 : G)⁻¹ * p.1, p.2) = p :=
      fun p => Prod.ext (by rw [inv_one, one_mul]) rfl
    refine grpd_ext hobj (fun {p q} φ => free_hom_ext ?_)
    exact (eqToHom_conj_refl _ _ rfl).trans
      (free_eqToHom_conj_snd (G := G) (X := X) (hobj p) (hobj q) rfl rfl φ).symm
  map_comp {u v w} φ ψ := by
    rcases pt_eq u with rfl
    rcases pt_eq v with rfl
    rcases pt_eq w with rfl
    have hobj : ∀ p : FreeObj G X,
        (show FreeObj G X from ((φ.unop * ψ.unop)⁻¹ * p.1, p.2)) =
          (show FreeObj G X from (ψ.unop⁻¹ * (φ.unop⁻¹ * p.1), p.2)) :=
      fun p => Prod.ext (by rw [mul_inv_rev, mul_assoc]) rfl
    refine grpd_ext hobj (fun {p q} α => free_hom_ext ?_)
    exact (eqToHom_conj_refl _ _ rfl).trans
      (free_eqToHom_conj_snd (G := G) (X := X) (hobj p) (hobj q) rfl rfl
        (show (show FreeObj G X from (ψ.unop⁻¹ * (φ.unop⁻¹ * p.1), p.2)) ⟶
          (show FreeObj G X from (ψ.unop⁻¹ * (φ.unop⁻¹ * q.1), q.2)) from
          (⟨congrArg (fun t => ψ.unop⁻¹ * (φ.unop⁻¹ * t)) α.1.down⟩, α.2))).symm

private def freeMapFunctor {G : Type} [Group G] {X Y : Grpd.{0, 0}} (f : X ⟶ Y) :
    Grpd.of (FreeObj G X) ⟶ Grpd.of (FreeObj G Y) where
  obj p := (p.1, f.obj p.2)
  map φ := (φ.1, f.map φ.2)
  map_id p := Prod.ext rfl (f.map_id p.2)
  map_comp φ ψ := Prod.ext rfl (f.map_comp φ.2 ψ.2)

private def freeOrbit (G : Type) [Group G] : Grpd.{0, 0} ⥤ GGrpd G where
  obj X := freeAction G X
  map f :=
    { app := fun _ => freeMapFunctor f
      naturality := fun _ _ _ => grpd_ext (fun _ => rfl) (fun _ => eqToHom_conj_refl _ _ rfl) }
  map_id _ := by
    ext _ : 2
    exact grpd_ext (fun _ => rfl) (fun _ => eqToHom_conj_refl _ _ rfl)
  map_comp _ _ := by
    ext _ : 2
    exact grpd_ext (fun _ => rfl) (fun _ => eqToHom_conj_refl _ _ rfl)

private lemma bot_act_eq_id {G : Type} [Group G] (W : GGrpd G)
    (k : (⊥ : Subgroup G)) :
    ((restrictSubgroup (⊥ : Subgroup G)).obj W).map (actHom k) = 𝟙 (W.obj (pt G)) := by
  have hk : (k : G) = 1 := Subgroup.mem_bot.mp k.2
  change W.map (actHom (k : G)) = 𝟙 (W.obj (pt G))
  rw [hk, actHom_one, W.map_id]

private lemma bot_obj_fixed {G : Type} [Group G] (W : GGrpd G) (x : W.obj (pt G))
    (k : (⊥ : Subgroup G)) :
    (((restrictSubgroup (⊥ : Subgroup G)).obj W).map (actHom k)).obj x = x :=
  grpd_congr_obj (bot_act_eq_id W k) x

private lemma bot_hom_fixed {G : Type} [Group G] (W : GGrpd G) {x y : W.obj (pt G)}
    (φ : x ⟶ y) (k : (⊥ : Subgroup G)) :
    eqToHom (bot_obj_fixed W x k).symm ≫
      (((restrictSubgroup (⊥ : Subgroup G)).obj W).map (actHom k)).map φ ≫
      eqToHom (bot_obj_fixed W y k) = φ := by
  have hmap := grpd_congr_hom (bot_act_eq_id W k) φ
  rw [hmap]
  exact eqToHom_cancel_conj (bot_obj_fixed W x k) (bot_obj_fixed W y k) φ

private def freeAdjTo {G : Type} [Group G] {X : Grpd.{0, 0}} {W : GGrpd G}
    (η : (freeOrbit G).obj X ⟶ W) :
    X ⟶ (restrictSubgroup (⊥ : Subgroup G) ⋙ invariants (⊥ : Subgroup G)).obj W where
  obj x := ⟨(η.app (pt G)).obj ((1 : G), x), bot_obj_fixed W _⟩
  map φ := ⟨(η.app (pt G)).map (freeHomMk (G := G) (X := X) 1 φ), bot_hom_fixed W _⟩
  map_id x := invHom_ext ((η.app (pt G)).map_id ((1 : G), x))
  map_comp φ ψ := invHom_ext
    ((η.app (pt G)).map_comp
      (freeHomMk (G := G) (X := X) 1 φ)
      (freeHomMk (G := G) (X := X) 1 ψ))

private def freeAdjFromApp {G : Type} [Group G] {X : Grpd.{0, 0}} {W : GGrpd G}
    (F : X ⟶ (restrictSubgroup (⊥ : Subgroup G) ⋙ invariants (⊥ : Subgroup G)).obj W) :
    Grpd.of (FreeObj G X) ⟶ W.obj (pt G) where
  obj p := (W.map (actHom p.1⁻¹)).obj (F.obj p.2).1
  map {p q} φ :=
    eqToHom (show (W.map (actHom p.1⁻¹)).obj (F.obj p.2).1 =
        (W.map (actHom q.1⁻¹)).obj (F.obj p.2).1 by rw [φ.1.down]) ≫
      (W.map (actHom q.1⁻¹)).map (F.map φ.2).1
  map_id p := by
    change eqToHom rfl ≫ (W.map (actHom p.1⁻¹)).map (F.map (𝟙 p.2)).1 = _
    rw [eqToHom_refl, Category.id_comp, F.map_id]
    exact (W.map (actHom p.1⁻¹)).map_id (F.obj p.2).1
  map_comp {p q r} φ ψ := by
    rcases p with ⟨a, x⟩
    rcases q with ⟨b, y⟩
    rcases r with ⟨c, z⟩
    rcases φ with ⟨⟨h₁⟩, φ₂⟩
    rcases ψ with ⟨⟨h₂⟩, ψ₂⟩
    cases h₁; cases h₂
    change eqToHom rfl ≫ (W.map (actHom a⁻¹)).map (F.map (φ₂ ≫ ψ₂)).1 =
      (eqToHom rfl ≫ (W.map (actHom a⁻¹)).map (F.map φ₂).1) ≫
        (eqToHom rfl ≫ (W.map (actHom a⁻¹)).map (F.map ψ₂).1)
    simp only [eqToHom_refl, Category.id_comp, F.map_comp]
    exact (W.map (actHom a⁻¹)).map_comp (F.map φ₂).1 (F.map ψ₂).1

private def freeAdjFrom {G : Type} [Group G] {X : Grpd.{0, 0}} {W : GGrpd G}
    (F : X ⟶ (restrictSubgroup (⊥ : Subgroup G) ⋙ invariants (⊥ : Subgroup G)).obj W) :
    (freeOrbit G).obj X ⟶ W where
  app _ := freeAdjFromApp F
  naturality {u v} γ := by
    rcases pt_eq u with rfl
    rcases pt_eq v with rfl
    have hmul : ∀ a : G,
        W.map (actHom (γ.unop⁻¹ * a)⁻¹) =
          W.map (actHom a⁻¹) ≫ W.map (actHom γ.unop) := fun a => by
      rw [mul_inv_rev, inv_inv, actHom_mul, W.map_comp]
    refine grpd_ext
      (fun p => grpd_congr_obj (hmul p.1) (F.obj p.2).1)
      (fun {p q} φ => ?_)
    rcases p with ⟨a, x⟩
    rcases q with ⟨b, y⟩
    rcases φ with ⟨⟨hab⟩, φ₂⟩
    cases hab
    change eqToHom rfl ≫ (W.map (actHom (γ.unop⁻¹ * a)⁻¹)).map (F.map φ₂).1 =
      eqToHom _ ≫
        (W.map (actHom γ.unop)).map
          (eqToHom rfl ≫ (W.map (actHom a⁻¹)).map (F.map φ₂).1) ≫
        eqToHom _
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
    exact grpd_congr_hom (hmul a) (F.map φ₂).1

private def freeOrbitAdj (G : Type) [Group G] :
    freeOrbit G ⊣ restrictSubgroup (⊥ : Subgroup G) ⋙ invariants (⊥ : Subgroup G) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X W =>
        { toFun := freeAdjTo
          invFun := freeAdjFrom
          left_inv := fun η => by
            ext u : 2
            rcases pt_eq u with rfl
            have hobj : ∀ p : (((freeOrbit G).obj X).obj (pt G)),
                ((freeAdjFrom (freeAdjTo η)).app (pt G)).obj p = (η.app (pt G)).obj p :=
              fun p => by
                rcases p with ⟨a, x⟩
                have h : (W.map (actHom a⁻¹)).obj ((η.app (pt G)).obj (1, x)) =
                    (η.app (pt G)).obj (a⁻¹⁻¹ * 1, x) :=
                  (grpd_congr_obj (η.naturality (actHom a⁻¹)) (1, x)).symm
                have ha : a⁻¹⁻¹ * (1 : G) = a := by rw [inv_inv, mul_one]
                exact h.trans (congrArg (fun t => (η.app (pt G)).obj (t, x)) ha)
            refine grpd_ext hobj (fun {p q} φ => ?_)
            rcases p with ⟨a, x⟩
            rcases q with ⟨b, y⟩
            rcases φ with ⟨⟨hab⟩, φ₂⟩
            cases hab
            have hnat := grpd_congr_hom (η.naturality (actHom a⁻¹)).symm
              (freeHomMk (G := G) (X := X) 1 φ₂)
            have ha : a⁻¹⁻¹ * (1 : G) = a := by rw [inv_inv, mul_one]
            have hrew := freeHomMk_map_congr (G := G) (X := X) (η.app (pt G)) ha φ₂
            have hlhs : ((freeAdjFrom (freeAdjTo η)).app (pt G)).map
                (freeHomMk (G := G) (X := X) a φ₂) =
                (W.map (actHom a⁻¹)).map
                  ((η.app (pt G)).map (freeHomMk (G := G) (X := X) 1 φ₂)) :=
              Category.id_comp _
            exact hlhs.trans (eqToHom_conj_trans
              (grpd_congr_obj (η.naturality (actHom a⁻¹)) (1, x)).symm
              (congrArg (fun t => (η.app (pt G)).obj (t, x)) ha)
              (grpd_congr_obj (η.naturality (actHom a⁻¹)) (1, y)).symm
              (congrArg (fun t => (η.app (pt G)).obj (t, y)) ha)
              hnat hrew)
          right_inv := fun F => by
            have hid : W.map (actHom (1 : G)⁻¹) = 𝟙 (W.obj (pt G)) := by
              rw [inv_one, actHom_one, W.map_id]
            have hobj : ∀ x : X, (freeAdjTo (freeAdjFrom F)).obj x = F.obj x :=
              fun x => Subtype.ext (grpd_congr_obj hid (F.obj x).1)
            refine grpd_ext hobj (fun {x y} φ => invHom_ext ?_)
            have hhom := grpd_congr_hom hid (F.map φ).1
            have hlhs : ((freeAdjTo (freeAdjFrom F)).map φ).1 =
                (W.map (actHom (1 : G)⁻¹)).map (F.map φ).1 :=
              Category.id_comp _
            have hrhs := inv_eqToHom_conj_val (M := (⊥ : Subgroup G))
              (W := (restrictSubgroup (⊥ : Subgroup G)).obj W) (hobj x) (hobj y) (F.map φ)
            exact (hlhs.trans hhom).trans hrhs.symm }
      homEquiv_naturality_left_symm := fun _ _ => by
        ext u : 2
        rcases pt_eq u with rfl
        refine grpd_ext (fun _ => rfl) (fun {p q} φ => ?_)
        rcases p with ⟨a, x⟩
        rcases q with ⟨b, y⟩
        rcases φ with ⟨⟨hab⟩, φ₂⟩
        cases hab
        exact eqToHom_conj_refl _ _ rfl
      homEquiv_naturality_right := fun _ _ =>
        grpd_ext (fun _ => rfl) (fun _ => eqToHom_conj_refl _ _ rfl) }

private abbrev C2 : Type := Multiplicative (ZMod 2)

private def tau : C2 := Multiplicative.ofAdd (1 : ZMod 2)

private lemma tau_ne_one : tau ≠ 1 := by
  intro h
  exact one_ne_zero (Multiplicative.ofAdd.injective h)

private abbrev BC2 : Grpd.{0, 0} := Grpd.of (SingleObj C2)

private abbrev PtGrpd : Grpd.{0, 0} := Grpd.of (SingleObj Unit)

private def collapse : BC2 ⟶ PtGrpd where
  obj _ := SingleObj.star Unit
  map _ := 𝟙 (SingleObj.star Unit)

private lemma isCofibration_collapse : IsCofibration collapse := by
  intro E B p hp
  have _ : p.IsEquivalence := hp.2
  refine ⟨fun {u v} sq => ⟨⟨?_, ?_, ?_⟩⟩⟩
  · exact
      { obj := fun _ => u.obj (SingleObj.star C2)
        map := fun _ => 𝟙 (u.obj (SingleObj.star C2)) }
  · refine grpd_ext (fun _ => rfl) (fun {x y} φ => ?_)
    cases x; cases y
    apply eqToHom_conj_refl
    apply p.map_injective
    have hobj : p.obj (u.obj (SingleObj.star C2)) = v.obj (SingleObj.star Unit) :=
      grpd_congr_obj sq.w (SingleObj.star C2)
    have hhom : p.map (u.map φ) =
        eqToHom hobj ≫ v.map (𝟙 (SingleObj.star Unit)) ≫ eqToHom hobj.symm :=
      grpd_congr_hom sq.w φ
    have hvid : v.map (𝟙 (SingleObj.star Unit)) = 𝟙 (v.obj (SingleObj.star Unit)) :=
      v.map_id (SingleObj.star Unit)
    exact (p.map_id (u.obj (SingleObj.star C2))).trans
      ((by simp : 𝟙 _ = eqToHom hobj ≫ 𝟙 _ ≫ eqToHom hobj.symm).trans
        (by rw [← hvid]; exact hhom.symm))
  · have hobj : p.obj (u.obj (SingleObj.star C2)) = v.obj (SingleObj.star Unit) :=
      grpd_congr_obj sq.w (SingleObj.star C2)
    refine grpd_ext
      (fun y => by cases y; exact hobj)
      (fun {y₁ y₂} ψ => ?_)
    cases y₁; cases y₂
    rw [unit_hom_eq_id ψ]
    have hpid : p.map (𝟙 (u.obj (SingleObj.star C2))) = 𝟙 (p.obj (u.obj (SingleObj.star C2))) :=
      p.map_id (u.obj (SingleObj.star C2))
    have hvid : v.map (𝟙 (SingleObj.star Unit)) = 𝟙 (v.obj (SingleObj.star Unit)) :=
      v.map_id (SingleObj.star Unit)
    exact hpid.trans ((by simp : 𝟙 _ = eqToHom hobj ≫ 𝟙 _ ≫ eqToHom hobj.symm).trans
      (by rw [hvid]))

private def foldMap : (freeOrbit C2).obj BC2 ⟶ (trivialAction C2).obj BC2 where
  app _ :=
    { obj := fun p => p.2
      map := fun φ => φ.2 }
  naturality _ _ _ := grpd_ext (fun _ => rfl) (fun _ => eqToHom_conj_refl _ _ rfl)

private def projInl : (freeOrbit C2).obj PtGrpd ⟶ (trivialAction C2).obj PtGrpd where
  app _ :=
    { obj := fun _ => SingleObj.star Unit
      map := fun _ => 𝟙 (SingleObj.star Unit) }
  naturality _ _ _ := grpd_ext (fun _ => rfl) (fun _ => eqToHom_conj_refl _ _ rfl)

private def projInr : (trivialAction C2).obj BC2 ⟶ (trivialAction C2).obj PtGrpd :=
  (trivialAction C2).map collapse

private lemma pushout_comm :
    (freeOrbit C2).map collapse ≫ projInl = foldMap ≫ projInr := by
  ext _ : 2
  exact grpd_ext (fun _ => rfl) (fun _ => eqToHom_conj_refl _ _ rfl)

private def counterCocone :
    Limits.PushoutCocone ((freeOrbit C2).map collapse) foldMap :=
  Limits.PushoutCocone.mk projInl projInr pushout_comm

private def counterDesc (s : Limits.PushoutCocone ((freeOrbit C2).map collapse) foldMap) :
    (trivialAction C2).obj PtGrpd ⟶ s.pt where
  app _ :=
    { obj := fun _ => (s.inr.app (pt C2)).obj (SingleObj.star C2)
      map := fun _ => 𝟙 ((s.inr.app (pt C2)).obj (SingleObj.star C2)) }
  naturality {u v} γ := by
    rcases pt_eq u with rfl
    rcases pt_eq v with rfl
    have hobj : (s.inr.app (pt C2)).obj (SingleObj.star C2) =
        (s.pt.map γ).obj ((s.inr.app (pt C2)).obj (SingleObj.star C2)) :=
      grpd_congr_obj (s.inr.naturality γ) (SingleObj.star C2)
    refine grpd_ext (fun _ => hobj) (fun _ => ?_)
    change 𝟙 _ = eqToHom hobj ≫ (s.pt.map γ).map (𝟙 _) ≫ eqToHom hobj.symm
    rw [(s.pt.map γ).map_id]
    simp

private def counterCoconeIsColimit : Limits.IsColimit counterCocone :=
  Limits.PushoutCocone.IsColimit.mk pushout_comm counterDesc
    (fun s => by
      ext u : 2
      rcases pt_eq u with rfl
      have hobj : ∀ p : (((freeOrbit C2).obj PtGrpd).obj (pt C2)),
          ((projInl ≫ counterDesc s).app (pt C2)).obj p = (s.inl.app (pt C2)).obj p :=
        fun p => by
          rcases p with ⟨a, y⟩
          cases y
          exact (grpd_congr_obj (NatTrans.congr_app s.condition (pt C2))
            (a, SingleObj.star C2)).symm
      refine grpd_ext hobj (fun {p q} φ => ?_)
      rcases p with ⟨a, y₁⟩
      rcases q with ⟨b, y₂⟩
      cases y₁; cases y₂
      rcases φ with ⟨⟨hab⟩, φ₂⟩
      cases hab
      rw [unit_hom_eq_id φ₂]
      have hmapid : (s.inl.app (pt C2)).map
          (freeHomMk (G := C2) (X := PtGrpd) a (𝟙 (SingleObj.star Unit))) =
          𝟙 ((s.inl.app (pt C2)).obj (a, SingleObj.star Unit)) :=
        (s.inl.app (pt C2)).map_id (a, SingleObj.star Unit)
      change 𝟙 _ = eqToHom (hobj (a, SingleObj.star Unit)) ≫
        (s.inl.app (pt C2)).map
          (freeHomMk (G := C2) (X := PtGrpd) a (𝟙 (SingleObj.star Unit))) ≫
        eqToHom (hobj (a, SingleObj.star Unit)).symm
      exact (eqToHom_id_conj (hobj (a, SingleObj.star Unit))).trans
        (congrArg (fun k => eqToHom (hobj (a, SingleObj.star Unit)) ≫ k ≫
          eqToHom (hobj (a, SingleObj.star Unit)).symm) hmapid.symm))
    (fun s => by
      ext u : 2
      rcases pt_eq u with rfl
      refine grpd_ext (fun x => by cases x; rfl) (fun {x y} φ => ?_)
      cases x; cases y
      apply eqToHom_conj_refl
      have hcond := NatTrans.congr_app s.condition (pt C2)
      have hobj : (s.inl.app (pt C2)).obj (1, SingleObj.star Unit) =
          (s.inr.app (pt C2)).obj (SingleObj.star C2) :=
        grpd_congr_obj hcond (1, SingleObj.star C2)
      have hhom := grpd_congr_hom hcond (freeHomMk (G := C2) (X := BC2) 1 φ)
      have hmapid : (((freeOrbit C2).map collapse ≫ s.inl).app (pt C2)).map
          (freeHomMk (G := C2) (X := BC2) 1 φ) =
          𝟙 ((s.inl.app (pt C2)).obj (1, SingleObj.star Unit)) :=
        (s.inl.app (pt C2)).map_id ((1 : C2), SingleObj.star Unit)
      have h' : 𝟙 ((s.inl.app (pt C2)).obj (1, SingleObj.star Unit)) =
          eqToHom hobj ≫ (s.inr.app (pt C2)).map φ ≫ eqToHom hobj.symm :=
        hmapid.symm.trans hhom
      exact ((eqToHom_id_conj hobj.symm).trans
        (congrArg (fun k => eqToHom hobj.symm ≫ k ≫ eqToHom hobj) h')).trans
        (eqToHom_cancel_conj hobj hobj ((s.inr.app (pt C2)).map φ)))
    (fun s m _ hm₂ => by
      ext u : 2
      rcases pt_eq u with rfl
      have hobj : (m.app (pt C2)).obj (SingleObj.star Unit) =
          (s.inr.app (pt C2)).obj (SingleObj.star C2) :=
        grpd_congr_obj (NatTrans.congr_app hm₂ (pt C2)) (SingleObj.star C2)
      refine grpd_ext (fun y => by cases y; exact hobj) (fun {y₁ y₂} ψ => ?_)
      cases y₁; cases y₂
      rw [unit_hom_eq_id ψ]
      have hmid : (m.app (pt C2)).map (𝟙 (SingleObj.star Unit)) =
          𝟙 ((m.app (pt C2)).obj (SingleObj.star Unit)) :=
        (m.app (pt C2)).map_id (SingleObj.star Unit)
      exact hmid.trans (eqToHom_id_conj hobj))

private lemma free_top_fixed_isEmpty (X : Grpd.{0, 0}) :
    IsEmpty (((restrictSubgroup (⊤ : Subgroup C2) ⋙ invariants (⊤ : Subgroup C2)).obj
      ((freeOrbit C2).obj X))) := by
  refine ⟨fun z => tau_ne_one ?_⟩
  have hz : tau⁻¹ * z.1.1 = z.1.1 :=
    congrArg Prod.fst (z.2 ⟨tau, Subgroup.mem_top tau⟩)
  exact inv_eq_one.mp (mul_right_cancel (hz.trans (one_mul z.1.1).symm))

private def emptyFunctor {A B : Grpd.{0, 0}} (hA : IsEmpty A) : A ⟶ B where
  obj a := (hA.false a).elim
  map {a _} _ := (hA.false a).elim
  map_id a := (hA.false a).elim
  map_comp {a _ _} _ _ := (hA.false a).elim

private lemma from_empty_ext {A B : Grpd.{0, 0}} (hA : IsEmpty A) (f₁ f₂ : A ⟶ B) :
    f₁ = f₂ :=
  grpd_ext (fun a => (hA.false a).elim) (fun {a _} _ => (hA.false a).elim)

private theorem not_main : ¬ (type_of% @OMA.S_mo_196354.main) := by
  intro hmain
  let F : GGrpd C2 ⥤ Grpd.{0, 0} :=
    restrictSubgroup (⊤ : Subgroup C2) ⋙ invariants (⊤ : Subgroup C2)
  have hcell : IsCellular F :=
    hmain C2 (⊤ : Subgroup C2) (invariants (⊤ : Subgroup C2)) ⟨trivialActionAdj _⟩
  have _ : Limits.PreservesColimit
      (Limits.span ((freeOrbit C2).map collapse) foldMap) F :=
    hcell.1 (⊥ : Subgroup C2) (invariants (⊥ : Subgroup C2)) (freeOrbit C2)
      ⟨trivialActionAdj _⟩ ⟨freeOrbitAdj C2⟩ collapse isCofibration_collapse foldMap
  let hc : Limits.IsColimit (F.mapCocone counterCocone) :=
    Limits.isColimitOfPreserves F counterCoconeIsColimit
  have hEmpX : IsEmpty (F.obj ((freeOrbit C2).obj BC2)) := free_top_fixed_isEmpty BC2
  have hEmpY : IsEmpty (F.obj ((freeOrbit C2).obj PtGrpd)) := free_top_fixed_isEmpty PtGrpd
  let D := Limits.span ((freeOrbit C2).map collapse) foldMap ⋙ F
  let testCocone : Limits.Cocone D :=
    { pt := F.obj ((trivialAction C2).obj BC2)
      ι :=
        { app := fun j =>
            match j with
            | .none => emptyFunctor hEmpX
            | .left => emptyFunctor hEmpY
            | .right => 𝟙 (F.obj ((trivialAction C2).obj BC2))
          naturality := fun {i j} α => by
            cases i with
            | none => exact from_empty_ext hEmpX _ _
            | some p =>
              cases p with
              | left => exact from_empty_ext hEmpY _ _
              | right =>
                have hj : j = Limits.WalkingSpan.right :=
                  Limits.WidePushoutShape.Hom.rec (motive := fun {a b} _ =>
                    a = Limits.WalkingSpan.right → b = Limits.WalkingSpan.right)
                    (fun _ h => h) (fun _ h => nomatch h) α rfl
                subst hj
                have hα : α = 𝟙 Limits.WalkingSpan.right := Subsingleton.elim _ _
                rw [hα, D.map_id]; rfl } }
  let r : F.obj ((trivialAction C2).obj PtGrpd) ⟶ F.obj ((trivialAction C2).obj BC2) :=
    hc.desc testCocone
  have hr : F.map projInr ≫ r = 𝟙 (F.obj ((trivialAction C2).obj BC2)) :=
    hc.fac testCocone Limits.WalkingSpan.right
  let z₀ : F.obj ((trivialAction C2).obj BC2) := ⟨SingleObj.star C2, fun _ => rfl⟩
  let φ₁ : z₀ ⟶ z₀ :=
    ⟨(show SingleObj.star C2 ⟶ SingleObj.star C2 from (1 : C2)),
      fun _ => eqToHom_conj_refl_lhs _⟩
  let φ₂ : z₀ ⟶ z₀ :=
    ⟨(show SingleObj.star C2 ⟶ SingleObj.star C2 from tau),
      fun _ => eqToHom_conj_refl_lhs _⟩
  have hmap_eq : (F.map projInr).map φ₁ = (F.map projInr).map φ₂ :=
    invHom_ext ((unit_hom_eq_id _).trans (unit_hom_eq_id _).symm)
  have hobj : r.obj ((F.map projInr).obj z₀) = z₀ := grpd_congr_obj hr z₀
  have h₁ : r.map ((F.map projInr).map φ₁) = eqToHom hobj ≫ φ₁ ≫ eqToHom hobj.symm :=
    grpd_congr_hom hr φ₁
  have h₂ : r.map ((F.map projInr).map φ₂) = eqToHom hobj ≫ φ₂ ≫ eqToHom hobj.symm :=
    grpd_congr_hom hr φ₂
  have hconj : eqToHom hobj ≫ φ₁ ≫ eqToHom hobj.symm =
      eqToHom hobj ≫ φ₂ ≫ eqToHom hobj.symm :=
    h₁.symm.trans (by rw [hmap_eq, h₂])
  have hφ : φ₁ = φ₂ := by
    have hcancel := congrArg (fun k => eqToHom hobj.symm ≫ k ≫ eqToHom hobj) hconj
    simpa using hcancel
  exact tau_ne_one (congrArg Subtype.val hφ).symm

end Mo196354Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196354.main) :=
  Mo196354Proof.not_main
