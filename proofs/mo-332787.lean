import OMAStatements.S_mo_332787

universe u

namespace OMA.X_mo_332787
open CategoryTheory OMA.S_mo_332787

variable (X : SitePsh.{u})

/-- Two sections are locally equal: they agree on a covering sieve. -/
def rel (U : (X.B : Type u)ᵒᵖ) (x y : X.P.obj U) : Prop :=
  ∃ S ∈ X.J U.unop, ∀ ⦃V⦄ (g : V ⟶ U.unop), S g → X.P.map g.op x = X.P.map g.op y

def setoid (U : (X.B : Type u)ᵒᵖ) : Setoid (X.P.obj U) where
  r := rel X U
  iseqv := ⟨fun _ => ⟨⊤, X.J.top_mem _, fun _ _ _ => rfl⟩,
    fun ⟨S, hS, h⟩ => ⟨S, hS, fun _ g hg => (h g hg).symm⟩,
    fun ⟨S, hS, h⟩ ⟨T, hT, h'⟩ => ⟨S ⊓ T, X.J.intersection_covering hS hT,
      fun _ g hg => (h g hg.1).trans (h' g hg.2)⟩⟩

theorem rel_map {U U' : (X.B : Type u)ᵒᵖ} (k : U ⟶ U') {x y : X.P.obj U}
    (h : rel X U x y) : rel X U' (X.P.map k x) (X.P.map k y) := by
  obtain ⟨S, hS, h⟩ := h
  refine ⟨S.pullback k.unop, X.J.pullback_stable _ hS, fun V g hg => ?_⟩
  have := h (g ≫ k.unop) hg
  simpa using this

/-- The separated quotient. -/
def Psep : (X.B : Type u)ᵒᵖ ⥤ Type u where
  obj U := Quotient (setoid X U)
  map k := TypeCat.ofHom (Quotient.lift (fun x => Quotient.mk (setoid X _) (X.P.map k x))
    (fun _ _ h => Quotient.sound (rel_map X k h)))
  map_id U := by
    ext q
    obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := setoid X _) q
    simp
  map_comp f g := by
    ext q
    obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := setoid X _) q
    simp

theorem sep : Presieve.IsSeparated X.J (Psep X) := by
  intro U S hS x t₁ t₂ h₁ h₂
  have key : ∀ ⦃V⦄ (f : V ⟶ U), S f → (Psep X).map f.op t₁ = (Psep X).map f.op t₂ :=
    fun V f hf => (h₁ f hf).trans (h₂ f hf).symm
  obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := setoid X _) t₁
  obtain ⟨b, rfl⟩ := Quotient.exists_rep (s := setoid X _) t₂
  have key' : ∀ ⦃V⦄ (f : V ⟶ U), S f →
      rel X (Opposite.op V) (X.P.map f.op a) (X.P.map f.op b) :=
    fun V f hf => Quotient.exact (s := setoid X _) (key f hf)
  choose R hR hR' using key'
  apply Quotient.sound
  refine ⟨Sieve.bind S.arrows (fun _ f hf => R f hf), X.J.bind_covering hS (fun _ f hf => hR f hf), ?_⟩
  rintro W g ⟨V, g', f, hf, hg', rfl⟩
  have := hR' f hf g' hg'
  simpa using this

variable {X}

theorem resp {Y : SitePsh.{u}} (hY : Presieve.IsSeparated Y.J Y.P) (f : X.B ⥤ Y.B)
    (hf : CoverPreserving X.J Y.J f) (α : X.P ⟶ f.op ⋙ Y.P) (U : (X.B : Type u)ᵒᵖ)
    (x y : X.P.obj U) (h : rel X U x y) : α.app U x = α.app U y := by
  obtain ⟨S, hS, h⟩ := h
  refine (hY _ (hf.cover_preserve hS)).ext ?_
  rintro W k ⟨V, g, k', hg, rfl⟩
  have e := congrArg (α.app _) (h g hg)
  have n1 := NatTrans.naturality_apply α g.op x
  have n2 := NatTrans.naturality_apply α g.op y
  simp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op] at n1 n2
  simp only [op_comp, Functor.map_comp_apply]
  rw [← n1, ← n2, e]

def liftα {Y : SitePsh.{u}} (hY : Presieve.IsSeparated Y.J Y.P) (f : X.B ⥤ Y.B)
    (hf : CoverPreserving X.J Y.J f) (α : X.P ⟶ f.op ⋙ Y.P) : Psep X ⟶ f.op ⋙ Y.P where
  app U := TypeCat.ofHom (Quotient.lift (α.app U) (resp hY f hf α U))
  naturality U U' k := by
    ext q
    obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := setoid X _) q
    exact NatTrans.naturality_apply α k a

variable (X)

def π : X.P ⟶ (𝟭 X.B).op ⋙ Psep X where
  app U := TypeCat.ofHom (fun x => Quotient.mk (setoid X U) x)
  naturality _ _ _ := rfl

/-- The reflection, as an object of the separated subcategory. -/
def Lobj : (separatedObj.{u}).FullSubcategory := ⟨⟨X.B, X.J, Psep X⟩, sep X⟩

def unit : X ⟶ (separatedObj.{u}).ι.obj (Lobj X) := ⟨𝟭 _, idCoverPreserving X.J, π X⟩

def e (Y : (separatedObj.{u}).FullSubcategory) :
    (Lobj X ⟶ Y) ≃ (X ⟶ (separatedObj.{u}).ι.obj Y) where
  toFun ψ := unit X ≫ ψ.hom
  invFun φ := InducedCategory.homMk
    (show SitePsh.Hom (Lobj X).obj Y.obj from ⟨φ.f, φ.cover, liftα Y.property φ.f φ.cover φ.α⟩)
  left_inv ψ := by
    rcases ψ with ⟨⟨f, hf, α⟩⟩
    have : liftα (X := X) Y.property f hf (π X ≫ Functor.whiskerLeft (𝟭 X.B).op α) = α := by
      refine NatTrans.ext (funext fun U => ?_)
      ext q
      obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := setoid X _) q
      rfl
    exact congrArg (fun a => (InducedCategory.homMk
      (show (Lobj X).obj ⟶ Y.obj from ⟨f, hf, a⟩) : Lobj X ⟶ Y)) this
  right_inv _ := rfl

theorem he (X' : SitePsh.{u}) (Y Y' : (separatedObj.{u}).FullSubcategory) (g : Y ⟶ Y')
    (h : Lobj X' ⟶ Y) : e X' Y' (h ≫ g) = e X' Y h ≫ (separatedObj.{u}).ι.map g := rfl

def refl1 : Reflective (separatedObj.{u}).ι where
  L := Adjunction.leftAdjointOfEquiv (fun X Y => e X Y) he
  adj := Adjunction.adjunctionOfEquivLeft (fun X Y => e X Y) he

/-- The reflection for morphisms of sites. -/
def LobjF (X : SiteMorPsh.{u}) : (separatedObjF.{u}).FullSubcategory :=
  ⟨⟨⟨X.obj.B, X.obj.J, Psep X.obj⟩⟩, sep X.obj⟩

def unitF (X : SiteMorPsh.{u}) : X ⟶ (separatedObjF.{u}).ι.obj (LobjF X) :=
  ⟨𝟭 _, idCoverPreserving X.obj.J, RepresentablyFlat.id, π X.obj⟩

def eF (X : SiteMorPsh.{u}) (Y : (separatedObjF.{u}).FullSubcategory) :
    (LobjF X ⟶ Y) ≃ (X ⟶ (separatedObjF.{u}).ι.obj Y) where
  toFun ψ := unitF X ≫ ψ.hom
  invFun φ := InducedCategory.homMk (show (LobjF X).obj ⟶ Y.obj from
    ⟨φ.f, φ.cover, φ.flat, liftα (X := X.obj) Y.property φ.f φ.cover φ.α⟩)
  left_inv ψ := by
    rcases ψ with ⟨⟨f, hf, hfl, α⟩⟩
    have : liftα (X := X.obj) Y.property f hf
        (π X.obj ≫ Functor.whiskerLeft (𝟭 X.obj.B).op α) = α := by
      refine NatTrans.ext (funext fun U => ?_)
      ext q
      obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := setoid X.obj _) q
      rfl
    exact congrArg (fun a => (InducedCategory.homMk
      (show (LobjF X).obj ⟶ Y.obj from ⟨f, hf, hfl, a⟩) : LobjF X ⟶ Y)) this
  right_inv _ := rfl

theorem heF (X' : SiteMorPsh.{u}) (Y Y' : (separatedObjF.{u}).FullSubcategory) (g : Y ⟶ Y')
    (h : LobjF X' ⟶ Y) : eF X' Y' (h ≫ g) = eF X' Y h ≫ (separatedObjF.{u}).ι.map g := rfl

def refl2 : Reflective (separatedObjF.{u}).ι where
  L := Adjunction.leftAdjointOfEquiv (fun X Y => eF X Y) heF
  adj := Adjunction.adjunctionOfEquivLeft (fun X Y => eF X Y) heF

end OMA.X_mo_332787

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_332787.main := by
  exact ⟨⟨OMA.X_mo_332787.refl1⟩, ⟨OMA.X_mo_332787.refl2⟩⟩
