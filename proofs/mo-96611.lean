import OMAStatements.S_mo_96611

namespace OMA.S_mo_96611_Proof

open OMA.S_mo_96611

/-! ### Section 1: Basic `castTwo`, `TwoIso`, and `IsoHom` lemmas -/

lemma plift_eq {P : Prop} (a b : PLift P) : a = b := by
  cases a; cases b; rfl

lemma castTwo_rfl {C : StrictTwoCat} {a b : C.Obj} {f g : C.Hom a b}
    (α : C.Two f g) : castTwo rfl rfl α = α := rfl

lemma castTwo_trans {C : StrictTwoCat} {a b : C.Obj}
    {f₁ f₂ f₃ g₁ g₂ g₃ : C.Hom a b}
    (hf₁ : f₁ = f₂) (hf₂ : f₂ = f₃) (hg₁ : g₁ = g₂) (hg₂ : g₂ = g₃)
    (α : C.Two f₁ g₁) :
    castTwo hf₂ hg₂ (castTwo hf₁ hg₁ α) = castTwo (hf₁.trans hf₂) (hg₁.trans hg₂) α := by
  cases hf₁; cases hf₂; cases hg₁; cases hg₂; rfl

lemma castTwo_vcomp {C : StrictTwoCat} {a b : C.Obj}
    {f f' g g' h h' : C.Hom a b}
    (hf : f = f') (hg : g = g') (hh : h = h')
    (β : C.Two g h) (α : C.Two f g) :
    castTwo hf hh (C.vcomp β α) = C.vcomp (castTwo hg hh β) (castTwo hf hg α) := by
  cases hf; cases hg; cases hh; rfl

lemma castTwo_hcomp_left {C : StrictTwoCat} {a b c : C.Obj}
    {g₁ g₁' g₂ g₂' : C.Hom b c} {f₁ f₂ : C.Hom a b}
    (hg₁ : g₁ = g₁') (hg₂ : g₂ = g₂') (β : C.Two g₁ g₂) (α : C.Two f₁ f₂) :
    C.hcomp (castTwo hg₁ hg₂ β) α =
      castTwo (congrArg (fun x => C.comp1 x f₁) hg₁) (congrArg (fun x => C.comp1 x f₂) hg₂)
        (C.hcomp β α) := by
  cases hg₁; cases hg₂; rfl

lemma castTwo_hcomp_right {C : StrictTwoCat} {a b c : C.Obj}
    {g₁ g₂ : C.Hom b c} {f₁ f₁' f₂ f₂' : C.Hom a b}
    (hf₁ : f₁ = f₁') (hf₂ : f₂ = f₂') (β : C.Two g₁ g₂) (α : C.Two f₁ f₂) :
    C.hcomp β (castTwo hf₁ hf₂ α) =
      castTwo (congrArg (C.comp1 g₁) hf₁) (congrArg (C.comp1 g₂) hf₂)
        (C.hcomp β α) := by
  cases hf₁; cases hf₂; rfl

lemma castTwo_id2 {C : StrictTwoCat} {a b : C.Obj} {f g : C.Hom a b} (h : f = g) :
    castTwo h h (C.id2 f) = C.id2 g := by
  cases h; rfl

lemma map2_castTwo {C D : StrictTwoCat} (K : StrictTwoFunctor C D) {a b : C.Obj}
    {f f' g g' : C.Hom a b} (hf : f = f') (hg : g = g') (α : C.Two f g) :
    K.map2 (castTwo hf hg α) = castTwo (congrArg K.map1 hf) (congrArg K.map1 hg) (K.map2 α) := by
  cases hf; cases hg; rfl

lemma vcomp_castTwo_id2_left {C : StrictTwoCat} {a b : C.Obj}
    {f g g' h : C.Hom a b} (hg : h = g) (hg' : h = g') (α : C.Two f g) :
    C.vcomp (castTwo hg hg' (C.id2 h)) α = castTwo rfl (hg.symm.trans hg') α := by
  cases hg; cases hg'; exact C.vcomp_id_left α

lemma vcomp_castTwo_id2_right {C : StrictTwoCat} {a b : C.Obj}
    {f f' g h : C.Hom a b} (hf : h = f) (hf' : h = f') (α : C.Two f' g) :
    C.vcomp α (castTwo hf hf' (C.id2 h)) = castTwo (hf'.symm.trans hf) rfl α := by
  cases hf; cases hf'; exact C.vcomp_id_right α

lemma hcomp_assoc_cast {C : StrictTwoCat} {a b c d : C.Obj}
    {h h' : C.Hom c d} {g g' : C.Hom b c} {f f' : C.Hom a b}
    (γ : C.Two h h') (β : C.Two g g') (α : C.Two f f') :
    castTwo (C.comp1_assoc h g f) (C.comp1_assoc h' g' f') (C.hcomp (C.hcomp γ β) α) =
      C.hcomp γ (C.hcomp β α) :=
  C.hcomp_assoc γ β α

lemma hcomp_id_left_cast {C : StrictTwoCat} {a b : C.Obj} {f f' : C.Hom a b}
    (α : C.Two f f') :
    castTwo (C.comp1_id_left f) (C.comp1_id_left f') (C.hcomp (C.id2 (C.id1 b)) α) = α :=
  C.hcomp_id_left α

lemma hcomp_id_right_cast {C : StrictTwoCat} {a b : C.Obj} {f f' : C.Hom a b}
    (α : C.Two f f') :
    castTwo (C.comp1_id_right f) (C.comp1_id_right f') (C.hcomp α (C.id2 (C.id1 a))) = α :=
  C.hcomp_id_right α

def twoIsoRefl (C : StrictTwoCat) {a b : C.Obj} (f : C.Hom a b) : TwoIso C f f where
  hom := C.id2 f
  inv := C.id2 f
  inv_hom := C.vcomp_id_left _
  hom_inv := C.vcomp_id_left _

def twoIsoSymm {C : StrictTwoCat} {a b : C.Obj} {f g : C.Hom a b}
    (u : TwoIso C f g) : TwoIso C g f where
  hom := u.inv
  inv := u.hom
  inv_hom := u.hom_inv
  hom_inv := u.inv_hom

def twoIsoTrans {C : StrictTwoCat} {a b : C.Obj} {f g h : C.Hom a b}
    (u : TwoIso C f g) (v : TwoIso C g h) : TwoIso C f h where
  hom := C.vcomp v.hom u.hom
  inv := C.vcomp u.inv v.inv
  inv_hom := by
    rw [C.vcomp_assoc, ← C.vcomp_assoc v.inv, v.inv_hom, C.vcomp_id_left, u.inv_hom]
  hom_inv := by
    rw [C.vcomp_assoc, ← C.vcomp_assoc u.hom, u.hom_inv, C.vcomp_id_left, v.hom_inv]

def twoIsoOfEq {C : StrictTwoCat} {a b : C.Obj} {f g : C.Hom a b} (h : f = g) :
    TwoIso C f g := by
  cases h; exact twoIsoRefl C f

def twoIsoHcomp {C : StrictTwoCat} {a b c : C.Obj}
    {g g' : C.Hom b c} {f f' : C.Hom a b}
    (v : TwoIso C g g') (u : TwoIso C f f') :
    TwoIso C (C.comp1 g f) (C.comp1 g' f') where
  hom := C.hcomp v.hom u.hom
  inv := C.hcomp v.inv u.inv
  inv_hom := by rw [← C.interchange, v.inv_hom, u.inv_hom, C.hcomp_id]
  hom_inv := by rw [← C.interchange, v.hom_inv, u.hom_inv, C.hcomp_id]

def twoIsoMap {A B : StrictTwoCat} (F : Pseudofunctor A B) {a b : A.Obj}
    {f g : A.Hom a b} (u : TwoIso A f g) : TwoIso B (F.map1 f) (F.map1 g) where
  hom := F.map2 u.hom
  inv := F.map2 u.inv
  inv_hom := by rw [← F.map2_vcomp, u.inv_hom, F.map2_id]
  hom_inv := by rw [← F.map2_vcomp, u.hom_inv, F.map2_id]

lemma twoIso_cast_iff {C : StrictTwoCat} {a a' : C.Obj} (h : a = a')
    (f g : C.Hom a a) :
    Nonempty (TwoIso C f g) ↔
      Nonempty (TwoIso C (cast (by rw [h]) f) (cast (by rw [h]) g)) := by
  cases h; exact Iff.rfl

def isoSetoid (C : StrictTwoCat) (a b : C.Obj) : Setoid (C.Hom a b) where
  r f g := Nonempty (TwoIso C f g)
  iseqv :=
    { refl := fun f => ⟨twoIsoRefl C f⟩
      symm := fun ⟨u⟩ => ⟨twoIsoSymm u⟩
      trans := fun ⟨u⟩ ⟨v⟩ => ⟨twoIsoTrans u v⟩ }

abbrev IsoHom (C : StrictTwoCat) (a b : C.Obj) : Type :=
  Quotient (isoSetoid C a b)

def isoHomLift {C : StrictTwoCat} {a b : C.Obj} {β : Type}
    (f : C.Hom a b → β) (hf : ∀ x y : C.Hom a b, Nonempty (TwoIso C x y) → f x = f y) :
    IsoHom C a b → β :=
  @Quotient.lift _ _ (isoSetoid C a b) f hf

lemma isoHom_sound {C : StrictTwoCat} {a b : C.Obj} {f g : C.Hom a b}
    (h : Nonempty (TwoIso C f g)) :
    Quotient.mk (isoSetoid C a b) f = Quotient.mk (isoSetoid C a b) g :=
  @Quotient.sound _ (isoSetoid C a b) f g h

lemma isoHom_exact {C : StrictTwoCat} {a b : C.Obj} {f g : C.Hom a b}
    (h : Quotient.mk (isoSetoid C a b) f = Quotient.mk (isoSetoid C a b) g) :
    Nonempty (TwoIso C f g) :=
  @Quotient.exact _ (isoSetoid C a b) f g h

/-- A biequivalence induces a bijection on isomorphism classes of endomorphisms. -/
lemma biequiv_isoHom_bijective {A B : StrictTwoCat} (Φ : Biequivalence A B) (a : A.Obj) :
    Function.Bijective (isoHomLift (fun f : A.Hom a a =>
      Quotient.mk (isoSetoid B (Φ.functor.obj a) (Φ.functor.obj a)) (Φ.functor.map1 f))
      (fun _ _ ⟨u⟩ => isoHom_sound ⟨twoIsoMap Φ.functor u⟩)) := by
  constructor
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun f₁ f₂ h => ?_) hq
    have ⟨u⟩ := isoHom_exact h
    have ⟨α, hα⟩ := (Φ.full_faithful_two f₁ f₂).2 u.hom
    have ⟨β, hβ⟩ := (Φ.full_faithful_two f₂ f₁).2 u.inv
    dsimp only at hα hβ
    apply isoHom_sound
    refine ⟨{ hom := α, inv := β, inv_hom := ?_, hom_inv := ?_ }⟩
    · apply (Φ.full_faithful_two f₁ f₁).1
      dsimp only
      rw [Φ.functor.map2_vcomp, hβ, hα, u.inv_hom, Φ.functor.map2_id]
    · apply (Φ.full_faithful_two f₂ f₂).1
      dsimp only
      rw [Φ.functor.map2_vcomp, hα, hβ, u.hom_inv, Φ.functor.map2_id]
  · intro q
    refine Quotient.inductionOn q (fun g => ?_)
    have ⟨f, ⟨u⟩⟩ := Φ.ess_surj_hom g
    exact ⟨Quotient.mk (isoSetoid A a a) f, isoHom_sound ⟨u⟩⟩

/-- An internal equivalence induces a bijection on isomorphism classes of endomorphisms. -/
lemma internalEquiv_isoHom_bijective {B : StrictTwoCat} {a b : B.Obj}
    (e : InternalEquiv B a b) :
    Function.Bijective (isoHomLift (fun f : B.Hom a a =>
      Quotient.mk (isoSetoid B b b) (B.comp1 e.toFun (B.comp1 f e.invFun)))
      (fun _ _ ⟨u⟩ => isoHom_sound ⟨twoIsoHcomp (twoIsoRefl B e.toFun)
        (twoIsoHcomp u (twoIsoRefl B e.invFun))⟩)) := by
  let fwd : IsoHom B a a → IsoHom B b b :=
    isoHomLift (fun f => Quotient.mk (isoSetoid B b b) (B.comp1 e.toFun (B.comp1 f e.invFun)))
      (fun _ _ ⟨u⟩ => isoHom_sound ⟨twoIsoHcomp (twoIsoRefl B e.toFun)
        (twoIsoHcomp u (twoIsoRefl B e.invFun))⟩)
  let bwd : IsoHom B b b → IsoHom B a a :=
    isoHomLift (fun g => Quotient.mk (isoSetoid B a a) (B.comp1 e.invFun (B.comp1 g e.toFun)))
      (fun _ _ ⟨u⟩ => isoHom_sound ⟨twoIsoHcomp (twoIsoRefl B e.invFun)
        (twoIsoHcomp u (twoIsoRefl B e.toFun))⟩)
  have hleft : ∀ q, bwd (fwd q) = q := by
    intro q
    refine Quotient.inductionOn q (fun f => ?_)
    apply isoHom_sound
    have h1 : TwoIso B (B.comp1 e.invFun (B.comp1 (B.comp1 e.toFun (B.comp1 f e.invFun)) e.toFun))
        (B.comp1 (B.comp1 e.invFun e.toFun) (B.comp1 f (B.comp1 e.invFun e.toFun))) :=
      twoIsoOfEq (by simp only [B.comp1_assoc])
    have h2 : TwoIso B (B.comp1 (B.comp1 e.invFun e.toFun) (B.comp1 f (B.comp1 e.invFun e.toFun)))
        (B.comp1 (B.id1 a) (B.comp1 f (B.id1 a))) :=
      twoIsoHcomp (twoIsoSymm e.unit) (twoIsoHcomp (twoIsoRefl B f) (twoIsoSymm e.unit))
    have h3 : TwoIso B (B.comp1 (B.id1 a) (B.comp1 f (B.id1 a))) f :=
      twoIsoOfEq (by rw [B.comp1_id_right, B.comp1_id_left])
    exact ⟨twoIsoTrans h1 (twoIsoTrans h2 h3)⟩
  have hright : ∀ q, fwd (bwd q) = q := by
    intro q
    refine Quotient.inductionOn q (fun g => ?_)
    apply isoHom_sound
    have h1 : TwoIso B (B.comp1 e.toFun (B.comp1 (B.comp1 e.invFun (B.comp1 g e.toFun)) e.invFun))
        (B.comp1 (B.comp1 e.toFun e.invFun) (B.comp1 g (B.comp1 e.toFun e.invFun))) :=
      twoIsoOfEq (by simp only [B.comp1_assoc])
    have h2 : TwoIso B (B.comp1 (B.comp1 e.toFun e.invFun) (B.comp1 g (B.comp1 e.toFun e.invFun)))
        (B.comp1 (B.id1 b) (B.comp1 g (B.id1 b))) :=
      twoIsoHcomp e.counit (twoIsoHcomp (twoIsoRefl B g) e.counit)
    have h3 : TwoIso B (B.comp1 (B.id1 b) (B.comp1 g (B.id1 b))) g :=
      twoIsoOfEq (by rw [B.comp1_id_right, B.comp1_id_left])
    exact ⟨twoIsoTrans h1 (twoIsoTrans h2 h3)⟩
  exact ⟨fun x y h => by rw [← hleft x, ← hleft y]; exact congrArg bwd h, fun y => ⟨bwd y, hright y⟩⟩

/-! ### Section 2: Counterexample strict 2-categories `term2Cat`, `arrow2Cat`, `boolMon2Cat` -/

/-- Terminal strict 2-category 1. -/
def term2Cat : StrictTwoCat where
  Obj := Unit
  Hom _ _ := Unit
  Two _ _ := Unit
  id1 _ := ()
  comp1 _ _ := ()
  comp1_assoc _ _ _ := rfl
  comp1_id_left _ := rfl
  comp1_id_right _ := rfl
  id2 _ := ()
  vcomp _ _ := ()
  vcomp_assoc _ _ _ := rfl
  vcomp_id_left _ := rfl
  vcomp_id_right _ := rfl
  hcomp _ _ := ()
  hcomp_id _ _ := rfl
  interchange _ _ _ _ := rfl
  hcomp_assoc _ _ _ := rfl
  hcomp_id_left _ := rfl
  hcomp_id_right _ := rfl

/-- Walking arrow strict 2-category 2 = (false → true), locally discrete. -/
def arrow2Cat : StrictTwoCat where
  Obj := Bool
  Hom a b := PLift (a = true → b = true)
  Two _ _ := Unit
  id1 _ := ⟨fun h => h⟩
  comp1 g f := ⟨fun h => g.down (f.down h)⟩
  comp1_assoc _ _ _ := rfl
  comp1_id_left _ := rfl
  comp1_id_right _ := rfl
  id2 _ := ()
  vcomp _ _ := ()
  vcomp_assoc _ _ _ := rfl
  vcomp_id_left _ := rfl
  vcomp_id_right _ := rfl
  hcomp _ _ := ()
  hcomp_id _ _ := rfl
  interchange _ _ _ _ := rfl
  hcomp_assoc _ _ _ := rfl
  hcomp_id_left _ := rfl
  hcomp_id_right _ := rfl

def arrowGen : arrow2Cat.Hom false true := ⟨fun h => Bool.noConfusion h⟩

/-- Delooping strict 2-category B(Bool, ≤, ∧, true). -/
def boolMon2Cat : StrictTwoCat where
  Obj := Unit
  Hom _ _ := Bool
  Two f g := PLift (f = true → g = true)
  id1 _ := true
  comp1 g f := g && f
  comp1_assoc h g f := Bool.and_assoc h g f
  comp1_id_left f := Bool.true_and f
  comp1_id_right f := Bool.and_true f
  id2 _ := ⟨fun h => h⟩
  vcomp β α := ⟨fun h => β.down (α.down h)⟩
  vcomp_assoc _ _ _ := plift_eq _ _
  vcomp_id_left _ := plift_eq _ _
  vcomp_id_right _ := plift_eq _ _
  hcomp β α := ⟨fun h => by
    have ⟨hg, hf⟩ := (Bool.and_eq_true _ _).mp h
    exact (Bool.and_eq_true _ _).mpr ⟨β.down hg, α.down hf⟩⟩
  hcomp_id _ _ := plift_eq _ _
  interchange _ _ _ _ := plift_eq _ _
  hcomp_assoc _ _ _ := plift_eq _ _
  hcomp_id_left _ := plift_eq _ _
  hcomp_id_right _ := plift_eq _ _

lemma boolMon2Cat_two_subsingleton {a b : boolMon2Cat.Obj} {f g : boolMon2Cat.Hom a b}
    (α β : boolMon2Cat.Two f g) : α = β :=
  plift_eq α β

lemma boolMon2Cat_twoIso_eq {a b : boolMon2Cat.Obj} {f g : boolMon2Cat.Hom a b}
    (u : TwoIso boolMon2Cat f g) : f = g := by
  cases f <;> cases g
  · rfl
  · exact False.elim (Bool.noConfusion (u.inv.down rfl))
  · exact False.elim (Bool.noConfusion (u.hom.down rfl))
  · rfl

/-! ### Section 3: Strict 2-functor extensionality, `FunLaxArrow`, and Yoneda for `T ≅ arrow2Cat` -/

def idStrictTwoFunctor (C : StrictTwoCat) : StrictTwoFunctor C C where
  obj a := a
  map1 f := f
  map2 α := α
  map1_id _ := rfl
  map1_comp _ _ := rfl
  map2_id _ := rfl
  map2_vcomp _ _ := rfl
  map2_hcomp _ _ := rfl

lemma compStrictTwoFunctor_id_right {C D : StrictTwoCat} (F : StrictTwoFunctor C D) :
    compStrictTwoFunctor F (idStrictTwoFunctor C) = F := by
  cases F; rfl

/-- Constant strict 2-functor from `term2Cat` to any strict 2-category. -/
def constTermFunctor {E : StrictTwoCat} (x : E.Obj) : StrictTwoFunctor term2Cat E where
  obj _ := x
  map1 _ := E.id1 x
  map2 _ := E.id2 (E.id1 x)
  map1_id _ := rfl
  map1_comp _ _ := (E.comp1_id_left (E.id1 x)).symm
  map2_id _ := rfl
  map2_vcomp _ _ := (E.vcomp_id_left _).symm
  map2_hcomp _ _ := by
    rw [E.hcomp_id]
    exact castTwo_id2 _

lemma strictTwoFunctor_term_ext {E : StrictTwoCat} {F G : StrictTwoFunctor term2Cat E}
    (h : F.obj () = G.obj ()) : F = G := by
  cases F with
  | mk o1 m1 n1 i1 c1 i2 v2 h2 =>
    cases G with
    | mk o2 m2 n2 i1' c1' i2' v2' h2' =>
      dsimp only at h
      have hobj : o1 = o2 := funext fun u => by cases u; exact h
      cases hobj
      have hm : @m1 = @m2 := by
        funext a b f; cases a; cases b; cases f
        exact (i1 ()).trans (i1' ()).symm
      cases hm
      have hn : @n1 = @n2 := by
        funext a b f g α; cases a; cases b; cases f; cases g; cases α
        exact (i2 ()).trans (i2' ()).symm
      cases hn
      rfl

def termStrictEquiv (E : StrictTwoCat) : E.Obj ≃ StrictTwoFunctor term2Cat E where
  toFun := constTermFunctor
  invFun F := F.obj ()
  left_inv _ := rfl
  right_inv _ := strictTwoFunctor_term_ext rfl

/-- `arrow2Cat` satisfies the lax Gray tensor universal property for `term2Cat ⊗_lax arrow2Cat`. -/
lemma isLaxGrayTensor_term_arrow : IsLaxGrayTensor term2Cat arrow2Cat arrow2Cat := by
  refine ⟨fun E FDE s => s.objEquiv.symm.trans (termStrictEquiv FDE), ?_⟩
  intro E E' FDE FDE' s s' K P hP H
  apply strictTwoFunctor_term_ext
  change s'.objEquiv.symm (compStrictTwoFunctor K H) = P.obj (s.objEquiv.symm H)
  apply s'.objEquiv.injective
  rw [s'.objEquiv.apply_symm_apply, hP (s.objEquiv.symm H), s.objEquiv.apply_symm_apply]

/-- Concrete 1-cells of `FunLax(arrow2Cat, E)`: a pair of 1-cells and a lax naturality 2-cell. -/
structure ArrowLaxCell {E : StrictTwoCat} (F G : StrictTwoFunctor arrow2Cat E) where
  app0 : E.Hom (F.obj false) (G.obj false)
  app1 : E.Hom (F.obj true) (G.obj true)
  sq : E.Two (E.comp1 (G.map1 arrowGen) app0) (E.comp1 app1 (F.map1 arrowGen))

/-- Concrete 2-cells of `FunLax(arrow2Cat, E)`. -/
structure ArrowLaxMod {E : StrictTwoCat} {F G : StrictTwoFunctor arrow2Cat E}
    (η θ : ArrowLaxCell F G) where
  m0 : E.Two η.app0 θ.app0
  m1 : E.Two η.app1 θ.app1
  nat : E.vcomp (E.hcomp m1 (E.id2 (F.map1 arrowGen))) η.sq =
    E.vcomp θ.sq (E.hcomp (E.id2 (G.map1 arrowGen)) m0)

lemma arrowLaxCell_ext {E : StrictTwoCat} {F G : StrictTwoFunctor arrow2Cat E}
    {η θ : ArrowLaxCell F G} (h0 : η.app0 = θ.app0) (h1 : η.app1 = θ.app1)
    (hsq : castTwo (congrArg (E.comp1 (G.map1 arrowGen)) h0)
      (congrArg (fun x => E.comp1 x (F.map1 arrowGen)) h1) η.sq = θ.sq) :
    η = θ := by
  cases η; cases θ; dsimp only at h0 h1 hsq; cases h0; cases h1
  dsimp only [castTwo] at hsq; cases hsq; rfl

lemma arrowLaxMod_ext {E : StrictTwoCat} {F G : StrictTwoFunctor arrow2Cat E}
    {η θ : ArrowLaxCell F G} {m n : ArrowLaxMod η θ}
    (h0 : m.m0 = n.m0) (h1 : m.m1 = n.m1) : m = n := by
  cases m; cases n; dsimp only at h0 h1; cases h0; cases h1; rfl

/-- Concrete strict 2-category `FunLax(arrow2Cat, E)` for any strict 2-category `E`. -/
lemma arrowLaxMod_cast_m0 {E : StrictTwoCat} {F G : StrictTwoFunctor arrow2Cat E}
    {η η' θ θ' : ArrowLaxCell F G} (h1 : η = η') (h2 : θ = θ') (m : ArrowLaxMod η θ) :
    (Eq.ndrec (motive := fun x => ArrowLaxMod x θ')
      (Eq.ndrec (motive := fun y => ArrowLaxMod η y) m h2) h1).m0 =
      castTwo (congrArg ArrowLaxCell.app0 h1) (congrArg ArrowLaxCell.app0 h2) m.m0 := by
  cases h1; cases h2; rfl

lemma arrowLaxMod_cast_m1 {E : StrictTwoCat} {F G : StrictTwoFunctor arrow2Cat E}
    {η η' θ θ' : ArrowLaxCell F G} (h1 : η = η') (h2 : θ = θ') (m : ArrowLaxMod η θ) :
    (Eq.ndrec (motive := fun x => ArrowLaxMod x θ')
      (Eq.ndrec (motive := fun y => ArrowLaxMod η y) m h2) h1).m1 =
      castTwo (congrArg ArrowLaxCell.app1 h1) (congrArg ArrowLaxCell.app1 h2) m.m1 := by
  cases h1; cases h2; rfl

def funLaxArrow (E : StrictTwoCat) : StrictTwoCat where
  Obj := StrictTwoFunctor arrow2Cat E
  Hom := ArrowLaxCell
  Two := ArrowLaxMod
  id1 F :=
    { app0 := E.id1 (F.obj false)
      app1 := E.id1 (F.obj true)
      sq := castTwo (E.comp1_id_right (F.map1 arrowGen)).symm
        (E.comp1_id_left (F.map1 arrowGen)).symm (E.id2 (F.map1 arrowGen)) }
  comp1 {F G H} θ η :=
    { app0 := E.comp1 θ.app0 η.app0
      app1 := E.comp1 θ.app1 η.app1
      sq := E.vcomp
        (castTwo rfl (E.comp1_assoc θ.app1 η.app1 (F.map1 arrowGen)).symm
          (E.hcomp (E.id2 θ.app1) η.sq))
        (castTwo (E.comp1_assoc (H.map1 arrowGen) θ.app0 η.app0)
          (E.comp1_assoc θ.app1 (G.map1 arrowGen) η.app0)
          (E.hcomp θ.sq (E.id2 η.app0))) }
  comp1_assoc {F G H K} ζ θ η := by
    apply arrowLaxCell_ext (E.comp1_assoc ζ.app0 θ.app0 η.app0) (E.comp1_assoc ζ.app1 θ.app1 η.app1)
    dsimp only
    rw [castTwo_vcomp _ (E.comp1_assoc ζ.app1 θ.app1 (E.comp1 (G.map1 arrowGen) η.app0) |>.trans
      (congrArg (E.comp1 ζ.app1) (E.comp1_assoc θ.app1 (G.map1 arrowGen) η.app0).symm)) _]
    have hL1 : castTwo (E.comp1_assoc (K.map1 arrowGen) (E.comp1 ζ.app0 θ.app0) η.app0 |>.trans
        (congrArg (E.comp1 (K.map1 arrowGen)) (E.comp1_assoc ζ.app0 θ.app0 η.app0)))
        (E.comp1_assoc (E.comp1 ζ.app1 θ.app1) (G.map1 arrowGen) η.app0 |>.trans
        ((E.comp1_assoc ζ.app1 θ.app1 (E.comp1 (G.map1 arrowGen) η.app0)).trans
          (congrArg (E.comp1 ζ.app1) (E.comp1_assoc θ.app1 (G.map1 arrowGen) η.app0).symm)))
        (E.hcomp (E.vcomp
          (castTwo rfl (E.comp1_assoc ζ.app1 θ.app1 (G.map1 arrowGen)).symm
            (E.hcomp (E.id2 ζ.app1) θ.sq))
          (castTwo (E.comp1_assoc (K.map1 arrowGen) ζ.app0 θ.app0)
            (E.comp1_assoc ζ.app1 (H.map1 arrowGen) θ.app0)
            (E.hcomp ζ.sq (E.id2 θ.app0)))) (E.id2 η.app0)) =
      E.vcomp
        (castTwo (E.comp1_assoc ζ.app1 (E.comp1 (H.map1 arrowGen) θ.app0) η.app0)
          (E.comp1_assoc ζ.app1 (E.comp1 θ.app1 (G.map1 arrowGen)) η.app0)
          (E.hcomp (E.hcomp (E.id2 ζ.app1) θ.sq) (E.id2 η.app0)))
        (castTwo ((E.comp1_assoc (E.comp1 (K.map1 arrowGen) ζ.app0) θ.app0 η.app0).trans
            (E.comp1_assoc (K.map1 arrowGen) ζ.app0 (E.comp1 θ.app0 η.app0)))
          ((congrArg (fun x => E.comp1 x η.app0) (E.comp1_assoc ζ.app1 (H.map1 arrowGen) θ.app0)).trans
            (E.comp1_assoc ζ.app1 (E.comp1 (H.map1 arrowGen) θ.app0) η.app0))
          (E.hcomp (E.hcomp ζ.sq (E.id2 θ.app0)) (E.id2 η.app0))) := by
      have hi := E.interchange
        (castTwo rfl (E.comp1_assoc ζ.app1 θ.app1 (G.map1 arrowGen)).symm
          (E.hcomp (E.id2 ζ.app1) θ.sq))
        (castTwo (E.comp1_assoc (K.map1 arrowGen) ζ.app0 θ.app0)
          (E.comp1_assoc ζ.app1 (H.map1 arrowGen) θ.app0)
          (E.hcomp ζ.sq (E.id2 θ.app0)))
        (E.id2 η.app0) (E.id2 η.app0)
      rw [E.vcomp_id_left] at hi
      erw [hi, castTwo_vcomp _ (E.comp1_assoc ζ.app1 (E.comp1 (H.map1 arrowGen) θ.app0) η.app0) _]
      congr 1
      · erw [castTwo_hcomp_left, castTwo_trans]
      · erw [castTwo_hcomp_left, castTwo_trans]
    erw [castTwo_trans, castTwo_trans, hL1, ← E.vcomp_assoc]
    have hmid :
      E.vcomp
        (castTwo
          (E.comp1_assoc ζ.app1 θ.app1 (E.comp1 (G.map1 arrowGen) η.app0) |>.trans
            (congrArg (E.comp1 ζ.app1) (E.comp1_assoc θ.app1 (G.map1 arrowGen) η.app0).symm))
          ((E.comp1_assoc (E.comp1 ζ.app1 θ.app1) η.app1 (F.map1 arrowGen)).symm.trans
            (congrArg (fun x => E.comp1 x (F.map1 arrowGen)) (E.comp1_assoc ζ.app1 θ.app1 η.app1)))
          (E.hcomp (E.id2 (E.comp1 ζ.app1 θ.app1)) η.sq))
        (castTwo (E.comp1_assoc ζ.app1 (E.comp1 (H.map1 arrowGen) θ.app0) η.app0)
          (E.comp1_assoc ζ.app1 (E.comp1 θ.app1 (G.map1 arrowGen)) η.app0)
          (E.hcomp (E.hcomp (E.id2 ζ.app1) θ.sq) (E.id2 η.app0))) =
      castTwo (congrArg (E.comp1 ζ.app1) (E.comp1_assoc (H.map1 arrowGen) θ.app0 η.app0).symm)
        (E.comp1_assoc ζ.app1 (E.comp1 θ.app1 η.app1) (F.map1 arrowGen)).symm
        (E.hcomp (E.id2 ζ.app1)
          (E.vcomp
            (castTwo rfl (E.comp1_assoc θ.app1 η.app1 (F.map1 arrowGen)).symm
              (E.hcomp (E.id2 θ.app1) η.sq))
            (castTwo (E.comp1_assoc (H.map1 arrowGen) θ.app0 η.app0)
              (E.comp1_assoc θ.app1 (G.map1 arrowGen) η.app0)
              (E.hcomp θ.sq (E.id2 η.app0))))) := by
      have hi2 := E.interchange (E.id2 ζ.app1) (E.id2 ζ.app1)
        (castTwo rfl (E.comp1_assoc θ.app1 η.app1 (F.map1 arrowGen)).symm
          (E.hcomp (E.id2 θ.app1) η.sq))
        (castTwo (E.comp1_assoc (H.map1 arrowGen) θ.app0 η.app0)
          (E.comp1_assoc θ.app1 (G.map1 arrowGen) η.app0)
          (E.hcomp θ.sq (E.id2 η.app0)))
      rw [E.vcomp_id_left] at hi2
      rw [hi2, castTwo_vcomp _ (congrArg (E.comp1 ζ.app1) (E.comp1_assoc θ.app1 (G.map1 arrowGen) η.app0).symm) _]
      congr 1
      · rw [castTwo_hcomp_right, castTwo_trans, ← E.hcomp_id ζ.app1 θ.app1, ← hcomp_assoc_cast, castTwo_trans]
      · rw [castTwo_hcomp_right, castTwo_trans, ← hcomp_assoc_cast, castTwo_trans]
    rw [hmid]
    refine (castTwo_rfl _).symm.trans
      ((castTwo_vcomp rfl (congrArg (E.comp1 ζ.app1) (E.comp1_assoc (H.map1 arrowGen) θ.app0 η.app0)) rfl _ _).trans ?_)
    congr 1
    · rw [castTwo_trans]
    · erw [castTwo_trans, ← E.hcomp_id θ.app0 η.app0, ← hcomp_assoc_cast, castTwo_trans]
  comp1_id_left {F G} η := by
    apply arrowLaxCell_ext (E.comp1_id_left η.app0) (E.comp1_id_left η.app1)
    rw [castTwo_vcomp _ (E.comp1_id_left (E.comp1 (G.map1 arrowGen) η.app0)) _]
    rw [castTwo_trans, castTwo_trans]
    have h1 : castTwo (E.comp1_id_left (E.comp1 (G.map1 arrowGen) η.app0))
        ((E.comp1_assoc (E.id1 (G.obj true)) η.app1 (F.map1 arrowGen)).symm.trans
          (congrArg (fun x => E.comp1 x (F.map1 arrowGen)) (E.comp1_id_left η.app1)))
        (E.hcomp (E.id2 (E.id1 (G.obj true))) η.sq) = η.sq :=
      hcomp_id_left_cast η.sq
    have h2 : castTwo ((E.comp1_assoc (G.map1 arrowGen) (E.id1 (G.obj false)) η.app0).trans
          (congrArg (E.comp1 (G.map1 arrowGen)) (E.comp1_id_left η.app0)))
        ((E.comp1_assoc (E.id1 (G.obj true)) (G.map1 arrowGen) η.app0).trans
          (E.comp1_id_left (E.comp1 (G.map1 arrowGen) η.app0)))
        (E.hcomp (castTwo (E.comp1_id_right (G.map1 arrowGen)).symm
          (E.comp1_id_left (G.map1 arrowGen)).symm (E.id2 (G.map1 arrowGen))) (E.id2 η.app0)) =
        E.id2 (E.comp1 (G.map1 arrowGen) η.app0) := by
      rw [castTwo_hcomp_left, castTwo_trans, E.hcomp_id]
      exact castTwo_id2 rfl
    change E.vcomp (castTwo _ _ (E.hcomp (E.id2 (E.id1 (G.obj true))) η.sq))
      (castTwo _ _ (E.hcomp (castTwo _ _ (E.id2 (G.map1 arrowGen))) (E.id2 η.app0))) = η.sq
    rw [h1, h2, E.vcomp_id_right]
  comp1_id_right {F G} η := by
    apply arrowLaxCell_ext (E.comp1_id_right η.app0) (E.comp1_id_right η.app1)
    rw [castTwo_vcomp _ (E.comp1_id_right (E.comp1 η.app1 (F.map1 arrowGen)) |>.symm.trans
        (E.comp1_assoc η.app1 (F.map1 arrowGen) (E.id1 (F.obj false)))).symm _]
    rw [castTwo_trans, castTwo_trans]
    have h1 : castTwo
        ((E.comp1_id_right (E.comp1 η.app1 (F.map1 arrowGen))).symm.trans
          (E.comp1_assoc η.app1 (F.map1 arrowGen) (E.id1 (F.obj false)))).symm
        ((E.comp1_assoc η.app1 (E.id1 (F.obj true)) (F.map1 arrowGen)).symm.trans
          (congrArg (fun x => E.comp1 x (F.map1 arrowGen)) (E.comp1_id_right η.app1)))
        (E.hcomp (E.id2 η.app1)
          (castTwo (E.comp1_id_right (F.map1 arrowGen)).symm
            (E.comp1_id_left (F.map1 arrowGen)).symm (E.id2 (F.map1 arrowGen)))) =
        E.id2 (E.comp1 η.app1 (F.map1 arrowGen)) := by
      rw [castTwo_hcomp_right, castTwo_trans, E.hcomp_id]
      exact castTwo_id2 rfl
    have h2 : castTwo ((E.comp1_assoc (G.map1 arrowGen) η.app0 (E.id1 (F.obj false))).trans
          (congrArg (E.comp1 (G.map1 arrowGen)) (E.comp1_id_right η.app0)))
        ((E.comp1_assoc η.app1 (F.map1 arrowGen) (E.id1 (F.obj false))).trans
          ((E.comp1_id_right (E.comp1 η.app1 (F.map1 arrowGen))).symm.trans
            (E.comp1_assoc η.app1 (F.map1 arrowGen) (E.id1 (F.obj false)))).symm)
        (E.hcomp η.sq (E.id2 (E.id1 (F.obj false)))) = η.sq :=
      hcomp_id_right_cast η.sq
    change E.vcomp (castTwo _ _ (E.hcomp (E.id2 η.app1) (castTwo _ _ (E.id2 (F.map1 arrowGen)))))
      (castTwo _ _ (E.hcomp η.sq (E.id2 (E.id1 (F.obj false))))) = η.sq
    rw [h1, h2, E.vcomp_id_left]
  id2 η :=
    { m0 := E.id2 η.app0
      m1 := E.id2 η.app1
      nat := by rw [E.hcomp_id, E.hcomp_id, E.vcomp_id_left, E.vcomp_id_right] }
  vcomp {F G} _ _ _ n m :=
    { m0 := E.vcomp n.m0 m.m0
      m1 := E.vcomp n.m1 m.m1
      nat := by
        have h1 : E.hcomp (E.vcomp n.m1 m.m1) (E.id2 (F.map1 arrowGen)) =
            E.vcomp (E.hcomp n.m1 (E.id2 (F.map1 arrowGen))) (E.hcomp m.m1 (E.id2 (F.map1 arrowGen))) := by
          rw [← E.interchange, E.vcomp_id_left]
        have h2 : E.hcomp (E.id2 (G.map1 arrowGen)) (E.vcomp n.m0 m.m0) =
            E.vcomp (E.hcomp (E.id2 (G.map1 arrowGen)) n.m0) (E.hcomp (E.id2 (G.map1 arrowGen)) m.m0) := by
          rw [← E.interchange, E.vcomp_id_left]
        rw [h1, E.vcomp_assoc, m.nat, ← E.vcomp_assoc, n.nat, E.vcomp_assoc, ← h2] }
  vcomp_assoc _ _ _ := arrowLaxMod_ext (E.vcomp_assoc _ _ _) (E.vcomp_assoc _ _ _)
  vcomp_id_left _ := arrowLaxMod_ext (E.vcomp_id_left _) (E.vcomp_id_left _)
  vcomp_id_right _ := arrowLaxMod_ext (E.vcomp_id_right _) (E.vcomp_id_right _)
  hcomp {F G H} {θ θ'} {η η'} n m :=
    { m0 := E.hcomp n.m0 m.m0
      m1 := E.hcomp n.m1 m.m1
      nat := by
        have h1 : E.hcomp (E.hcomp n.m1 m.m1) (E.id2 (F.map1 arrowGen)) =
            castTwo (E.comp1_assoc θ.app1 η.app1 (F.map1 arrowGen)).symm
              (E.comp1_assoc θ'.app1 η'.app1 (F.map1 arrowGen)).symm
              (E.hcomp n.m1 (E.hcomp m.m1 (E.id2 (F.map1 arrowGen)))) := by
          rw [← hcomp_assoc_cast, castTwo_trans, castTwo_rfl]
        have h2 : E.hcomp (E.id2 (H.map1 arrowGen)) (E.hcomp n.m0 m.m0) =
            castTwo (E.comp1_assoc (H.map1 arrowGen) θ.app0 η.app0)
              (E.comp1_assoc (H.map1 arrowGen) θ'.app0 η'.app0)
              (E.hcomp (E.hcomp (E.id2 (H.map1 arrowGen)) n.m0) m.m0) := by
          rw [hcomp_assoc_cast]
        dsimp only
        rw [h1, h2, ← E.vcomp_assoc, ← castTwo_vcomp rfl (E.comp1_assoc θ.app1 η.app1 (F.map1 arrowGen)).symm _,
            ← E.interchange, E.vcomp_id_right, m.nat]
        have hi1 : E.hcomp n.m1 (E.vcomp η'.sq (E.hcomp (E.id2 (G.map1 arrowGen)) m.m0)) =
            E.vcomp (E.hcomp (E.id2 θ'.app1) η'.sq) (E.hcomp n.m1 (E.hcomp (E.id2 (G.map1 arrowGen)) m.m0)) := by
          rw [← E.interchange, E.vcomp_id_left]
        rw [hi1, castTwo_vcomp rfl rfl (E.comp1_assoc θ'.app1 η'.app1 (F.map1 arrowGen)).symm, E.vcomp_assoc, E.vcomp_assoc]
        congr 1
        have h3 : E.hcomp n.m1 (E.hcomp (E.id2 (G.map1 arrowGen)) m.m0) =
            castTwo (E.comp1_assoc θ.app1 (G.map1 arrowGen) η.app0)
              (E.comp1_assoc θ'.app1 (G.map1 arrowGen) η'.app0)
              (E.hcomp (E.hcomp n.m1 (E.id2 (G.map1 arrowGen))) m.m0) :=
          (hcomp_assoc_cast n.m1 (E.id2 (G.map1 arrowGen)) m.m0).symm
        rw [castTwo_rfl, h3,
            ← castTwo_vcomp (E.comp1_assoc (H.map1 arrowGen) θ.app0 η.app0)
              (E.comp1_assoc θ.app1 (G.map1 arrowGen) η.app0)
              (E.comp1_assoc θ'.app1 (G.map1 arrowGen) η'.app0),
            ← E.interchange, E.vcomp_id_right, n.nat]
        have hi2 : E.hcomp (E.vcomp θ'.sq (E.hcomp (E.id2 (H.map1 arrowGen)) n.m0)) m.m0 =
            E.vcomp (E.hcomp θ'.sq (E.id2 η'.app0)) (E.hcomp (E.hcomp (E.id2 (H.map1 arrowGen)) n.m0) m.m0) := by
          rw [← E.interchange, E.vcomp_id_left]
        rw [hi2, castTwo_vcomp (E.comp1_assoc (H.map1 arrowGen) θ.app0 η.app0)
          (E.comp1_assoc (H.map1 arrowGen) θ'.app0 η'.app0)
          (E.comp1_assoc θ'.app1 (G.map1 arrowGen) η'.app0)] }
  hcomp_id _ _ := arrowLaxMod_ext (E.hcomp_id _ _) (E.hcomp_id _ _)
  interchange _ _ _ _ := arrowLaxMod_ext (E.interchange _ _ _ _) (E.interchange _ _ _ _)
  hcomp_assoc γ β α :=
    arrowLaxMod_ext
      ((arrowLaxMod_cast_m0 _ _ _).trans (hcomp_assoc_cast γ.m0 β.m0 α.m0))
      ((arrowLaxMod_cast_m1 _ _ _).trans (hcomp_assoc_cast γ.m1 β.m1 α.m1))
  hcomp_id_left α :=
    arrowLaxMod_ext
      ((arrowLaxMod_cast_m0 _ _ _).trans (hcomp_id_left_cast α.m0))
      ((arrowLaxMod_cast_m1 _ _ _).trans (hcomp_id_left_cast α.m1))
  hcomp_id_right α :=
    arrowLaxMod_ext
      ((arrowLaxMod_cast_m0 _ _ _).trans (hcomp_id_right_cast α.m0))
      ((arrowLaxMod_cast_m1 _ _ _).trans (hcomp_id_right_cast α.m1))

/-- Postcomposition strict 2-functor `FunLax(arrow2Cat, E) → FunLax(arrow2Cat, E')`. -/
def postcompFunLaxArrow {E E' : StrictTwoCat} (K : StrictTwoFunctor E E') :
    StrictTwoFunctor (funLaxArrow E) (funLaxArrow E') where
  obj F := compStrictTwoFunctor K F
  map1 {F G} η :=
    { app0 := K.map1 η.app0
      app1 := K.map1 η.app1
      sq := castTwo (K.map1_comp (G.map1 arrowGen) η.app0)
        (K.map1_comp η.app1 (F.map1 arrowGen)) (K.map2 η.sq) }
  map2 {F G} {η θ} m :=
    { m0 := K.map2 m.m0
      m1 := K.map2 m.m1
      nat := by
        have h := congrArg K.map2 m.nat
        rw [K.map2_vcomp, K.map2_vcomp] at h
        have h1 := K.map2_hcomp m.m1 (E.id2 (F.map1 arrowGen))
        have h2 := K.map2_hcomp (E.id2 (G.map1 arrowGen)) m.m0
        rw [K.map2_id] at h1 h2
        have hc := congrArg (castTwo (K.map1_comp (G.map1 arrowGen) η.app0)
          (K.map1_comp θ.app1 (F.map1 arrowGen))) h
        rw [castTwo_vcomp _ (K.map1_comp η.app1 (F.map1 arrowGen)) _,
            castTwo_vcomp _ (K.map1_comp (G.map1 arrowGen) θ.app0) _] at hc
        rw [h1, h2] at hc
        exact hc }
  map1_id F := by
    apply arrowLaxCell_ext (K.map1_id (F.obj false)) (K.map1_id (F.obj true))
    dsimp only [funLaxArrow, compStrictTwoFunctor]
    erw [map2_castTwo, castTwo_trans, castTwo_trans, K.map2_id]
  map1_comp {F G H} θ η := by
    apply arrowLaxCell_ext (K.map1_comp θ.app0 η.app0) (K.map1_comp θ.app1 η.app1)
    dsimp only [funLaxArrow, compStrictTwoFunctor]
    erw [castTwo_trans, K.map2_vcomp, castTwo_vcomp _
      ((K.map1_comp θ.app1 (E.comp1 (G.map1 arrowGen) η.app0)).trans
        (congrArg (E'.comp1 (K.map1 θ.app1)) (K.map1_comp (G.map1 arrowGen) η.app0))) _]
    congr 1
    · erw [map2_castTwo, castTwo_trans, castTwo_hcomp_right, castTwo_trans]
      have h1 := K.map2_hcomp (E.id2 θ.app1) η.sq
      rw [K.map2_id] at h1
      erw [← h1, castTwo_trans]
    · have hm := map2_castTwo K (E.comp1_assoc (H.map1 arrowGen) θ.app0 η.app0)
        (E.comp1_assoc θ.app1 (G.map1 arrowGen) η.app0) (E.hcomp θ.sq (E.id2 η.app0))
      erw [hm, castTwo_trans, castTwo_hcomp_left, castTwo_trans]
      have h2 := K.map2_hcomp θ.sq (E.id2 η.app0)
      rw [K.map2_id] at h2
      erw [← h2, castTwo_trans]
  map2_id η := arrowLaxMod_ext (K.map2_id η.app0) (K.map2_id η.app1)
  map2_vcomp n m := arrowLaxMod_ext (K.map2_vcomp n.m0 m.m0) (K.map2_vcomp n.m1 m.m1)
  map2_hcomp {F G H} {θ θ'} {η η'} β α := by
    have h0 : ∀ {u u' w w' : (funLaxArrow E').Hom (compStrictTwoFunctor K F) (compStrictTwoFunctor K H)}
        (h1 : u = u') (h2 : w = w') (m : (funLaxArrow E').Two u w),
        (castTwo (C := funLaxArrow E') h1 h2 m).m0 =
          castTwo (congrArg ArrowLaxCell.app0 h1) (congrArg ArrowLaxCell.app0 h2) m.m0 := by
      intro _ _ _ _ h1 h2 m; cases h1; cases h2; rfl
    have h1 : ∀ {u u' w w' : (funLaxArrow E').Hom (compStrictTwoFunctor K F) (compStrictTwoFunctor K H)}
        (h1 : u = u') (h2 : w = w') (m : (funLaxArrow E').Two u w),
        (castTwo (C := funLaxArrow E') h1 h2 m).m1 =
          castTwo (congrArg ArrowLaxCell.app1 h1) (congrArg ArrowLaxCell.app1 h2) m.m1 := by
      intro _ _ _ _ h1 h2 m; cases h1; cases h2; rfl
    exact arrowLaxMod_ext
      ((h0 _ _ _).trans (K.map2_hcomp β.m0 α.m0))
      ((h1 _ _ _).trans (K.map2_hcomp β.m1 α.m1))

/-- Helper: `funLaxArrow E` satisfies `FunLaxSpec arrow2Cat E (funLaxArrow E)`. -/
def arrowLaxCellToNat {E : StrictTwoCat} {F G : StrictTwoFunctor arrow2Cat E}
    (η : ArrowLaxCell F G) : LaxNatTrans (strictToPseudo F) (strictToPseudo G) where
  app := fun b => match b with | false => η.app0 | true => η.app1
  nat := fun {a b} f => match a, b with
    | false, false =>
      castTwo ((E.comp1_id_left η.app0).symm.trans (congrArg (fun x => E.comp1 x η.app0) (G.map1_id false).symm))
        ((E.comp1_id_right η.app0).symm.trans (congrArg (E.comp1 η.app0) (F.map1_id false).symm))
        (E.id2 η.app0)
    | true, true =>
      castTwo ((E.comp1_id_left η.app1).symm.trans (congrArg (fun x => E.comp1 x η.app1) (G.map1_id true).symm))
        ((E.comp1_id_right η.app1).symm.trans (congrArg (E.comp1 η.app1) (F.map1_id true).symm))
        (E.id2 η.app1)
    | false, true => η.sq
    | true, false => False.elim (Bool.noConfusion (f.down rfl))
  nat_two := fun {a b f g} α => by
    have hfg : f = g := plift_eq f g
    cases hfg
    have hα : α = arrow2Cat.id2 f := rfl
    rw [hα]
    dsimp only [strictToPseudo]
    rw [F.map2_id f, G.map2_id f, E.hcomp_id, E.hcomp_id, E.vcomp_id_left, E.vcomp_id_right]
  nat_id := fun a => by
    cases a <;>
    · dsimp only [strictToPseudo]
      erw [castTwo_hcomp_left, castTwo_hcomp_right, E.hcomp_id, E.hcomp_id,
        vcomp_castTwo_id2_right, vcomp_castTwo_id2_left, castTwo_trans, castTwo_trans]
  nat_comp := fun {a b c} g f => by
    cases a <;> cases b <;> cases c
    · dsimp only [strictToPseudo]
      erw [castTwo_hcomp_left, castTwo_hcomp_right, E.hcomp_id, E.hcomp_id,
        castTwo_hcomp_left, castTwo_hcomp_right, E.hcomp_id, E.hcomp_id,
        castTwo_trans, castTwo_trans,
        vcomp_castTwo_id2_right, vcomp_castTwo_id2_left, vcomp_castTwo_id2_left,
        castTwo_trans, castTwo_trans]
      have hg : g = arrow2Cat.id1 false := plift_eq _ _
      have e1 : E.comp1 (G.map1 g) η.app0 = η.app0 := by rw [hg, G.map1_id false, E.comp1_id_left]
      erw [← castTwo_id2 e1, castTwo_trans, castTwo_trans]
    · dsimp only [strictToPseudo]
      erw [castTwo_hcomp_left, castTwo_hcomp_right, E.hcomp_id, E.hcomp_id,
        castTwo_hcomp_right, E.hcomp_id, castTwo_trans,
        vcomp_castTwo_id2_right, vcomp_castTwo_id2_right, vcomp_castTwo_id2_left,
        castTwo_trans, castTwo_trans]
      erw [← castTwo_id2 (F.map1_id false).symm, castTwo_hcomp_right, castTwo_trans]
      have h1 := hcomp_id_right_cast η.sq
      exact (congrArg (castTwo _ _) h1.symm).trans (castTwo_trans _ _ _ _ _)
    · exact False.elim (Bool.noConfusion (g.down rfl))
    · dsimp only [strictToPseudo]
      erw [castTwo_hcomp_left, castTwo_hcomp_right, E.hcomp_id, E.hcomp_id,
        castTwo_hcomp_left, E.hcomp_id, castTwo_trans,
        vcomp_castTwo_id2_right, vcomp_castTwo_id2_left, vcomp_castTwo_id2_left,
        castTwo_trans, castTwo_trans]
      erw [← castTwo_id2 (G.map1_id true).symm, castTwo_hcomp_left, castTwo_trans]
      have h1 := hcomp_id_left_cast η.sq
      exact (congrArg (castTwo _ _) h1.symm).trans (castTwo_trans _ _ _ _ _)
    · exact False.elim (Bool.noConfusion (f.down rfl))
    · exact False.elim (Bool.noConfusion (f.down rfl))
    · exact False.elim (Bool.noConfusion (g.down rfl))
    · dsimp only [strictToPseudo]
      erw [castTwo_hcomp_left, castTwo_hcomp_right, E.hcomp_id, E.hcomp_id,
        castTwo_hcomp_left, castTwo_hcomp_right, E.hcomp_id, E.hcomp_id,
        castTwo_trans, castTwo_trans,
        vcomp_castTwo_id2_right, vcomp_castTwo_id2_left, vcomp_castTwo_id2_left,
        castTwo_trans, castTwo_trans]
      have hg : g = arrow2Cat.id1 true := plift_eq _ _
      have e1 : E.comp1 (G.map1 g) η.app1 = η.app1 := by rw [hg, G.map1_id true, E.comp1_id_left]
      erw [← castTwo_id2 e1, castTwo_trans, castTwo_trans]

lemma laxNatTrans_arrow_ext {E : StrictTwoCat} {F G : StrictTwoFunctor arrow2Cat E}
    {η θ : LaxNatTrans (strictToPseudo F) (strictToPseudo G)}
    (h0 : η.app false = θ.app false) (h1 : η.app true = θ.app true)
    (hsq : castTwo (congrArg (E.comp1 (G.map1 arrowGen)) h0)
      (congrArg (fun x => E.comp1 x (F.map1 arrowGen)) h1) (η.nat arrowGen) = θ.nat arrowGen) :
    η = θ := by
  have happ : η.app = θ.app := funext fun b => by cases b <;> assumption
  cases η with | mk a1 n1 _ id1 _ =>
  cases θ with | mk a2 n2 _ id2 _ =>
  dsimp only at happ h0 h1 hsq id1 id2
  cases happ
  have hn : @n1 = @n2 := by
    funext a b f
    cases a <;> cases b
    · have h12 := (id1 false).trans (id2 false).symm
      dsimp only [strictToPseudo] at h12
      erw [castTwo_hcomp_left, E.hcomp_id, vcomp_castTwo_id2_right, vcomp_castTwo_id2_right] at h12
      have hcancel := congrArg (castTwo (congrArg (fun z => E.comp1 z (a1 false)) (G.map1_id false).symm) rfl) h12
      erw [castTwo_trans, castTwo_trans, castTwo_rfl, castTwo_rfl] at hcancel
      exact hcancel
    · exact hsq
    · exact False.elim (Bool.noConfusion (f.down rfl))
    · have h12 := (id1 true).trans (id2 true).symm
      dsimp only [strictToPseudo] at h12
      erw [castTwo_hcomp_left, E.hcomp_id, vcomp_castTwo_id2_right, vcomp_castTwo_id2_right] at h12
      have hcancel := congrArg (castTwo (congrArg (fun z => E.comp1 z (a1 true)) (G.map1_id true).symm) rfl) h12
      erw [castTwo_trans, castTwo_trans, castTwo_rfl, castTwo_rfl] at hcancel
      exact hcancel
  cases hn; rfl

lemma mod_id_nat_aux {E : StrictTwoCat} {u v : E.Obj} {f g : E.Hom u v} (m : E.Two f g)
    {iF : E.Hom u u} (hiF : iF = E.id1 u) {iG : E.Hom v v} (hiG : iG = E.id1 v)
    {hf1 : f = E.comp1 iG f} {hg1 : f = E.comp1 f iF}
    {hf2 : g = E.comp1 iG g} {hg2 : g = E.comp1 g iF} :
    E.vcomp (E.hcomp m (E.id2 iF)) (castTwo hf1 hg1 (E.id2 f)) =
      E.vcomp (castTwo hf2 hg2 (E.id2 g)) (E.hcomp (E.id2 iG) m) := by
  cases hiF; cases hiG
  rw [vcomp_castTwo_id2_right, vcomp_castTwo_id2_left]
  have hL := hcomp_id_right_cast m
  have hR := hcomp_id_left_cast m
  have hCast := congrArg (castTwo (E.comp1_id_left f).symm (E.comp1_id_right g).symm) (hL.trans hR.symm)
  rw [castTwo_trans, castTwo_trans] at hCast
  exact hCast

def funLaxArrowSpec (E : StrictTwoCat) : FunLaxSpec arrow2Cat E (funLaxArrow E) where
  objEquiv := Equiv.refl _
  homEquiv F G :=
    { toFun := arrowLaxCellToNat
      invFun := fun η => ⟨η.app false, η.app true, η.nat arrowGen⟩
      left_inv := fun η => by cases η; rfl
      right_inv := fun η => laxNatTrans_arrow_ext rfl rfl rfl }
  twoEquiv {F G} η θ :=
    { toFun := fun m =>
        { app := fun b => match b with | false => m.m0 | true => m.m1
          naturality := fun {a b} f => by
            cases a <;> cases b
            · exact mod_id_nat_aux m.m0 (F.map1_id false) (G.map1_id false)
            · exact m.nat
            · exact False.elim (Bool.noConfusion (f.down rfl))
            · exact mod_id_nat_aux m.m1 (F.map1_id true) (G.map1_id true) }
      invFun := fun m => ⟨m.app false, m.app true, m.naturality arrowGen⟩
      left_inv := fun m => by cases m; rfl
      right_inv := fun m => by
        cases m with | mk app nat =>
        dsimp only; congr 1; funext b; cases b <;> rfl }
  twoEquiv_id _ x := by cases x <;> rfl
  twoEquiv_vcomp _ _ x := by cases x <;> rfl

lemma isPostcompFunLax_arrow {E E' : StrictTwoCat} (K : StrictTwoFunctor E E') :
    IsPostcompFunLax (funLaxArrowSpec E) (funLaxArrowSpec E') K (postcompFunLaxArrow K) :=
  fun _ => rfl

/-- Strict isomorphism of strict 2-categories. -/
structure StrictTwoCatIso (A B : StrictTwoCat) where
  toFun : StrictTwoFunctor A B
  invFun : StrictTwoFunctor B A
  left_inv : compStrictTwoFunctor invFun toFun = idStrictTwoFunctor A
  right_inv : compStrictTwoFunctor toFun invFun = idStrictTwoFunctor B

lemma strictTwoCatIso_map1_inj {A B : StrictTwoCat} (iso : StrictTwoCatIso A B)
    {u w : A.Obj} (p q : A.Hom u w)
    (hpq : iso.invFun.map1 (iso.toFun.map1 p) = iso.invFun.map1 (iso.toFun.map1 q)) :
    p = q := by
  have h1 : ∀ (K : StrictTwoFunctor A A) (_ : K = idStrictTwoFunctor A),
      K.map1 p = K.map1 q → p = q := by
    intro K hK hKp; cases hK; exact hKp
  exact h1 (compStrictTwoFunctor iso.invFun iso.toFun) iso.left_inv hpq

/-- Yoneda lemma: any `T` satisfying `IsLaxGrayTensor term2Cat arrow2Cat T`
    is strictly isomorphic to `arrow2Cat`. -/
lemma laxGray_yoneda_iso {T : StrictTwoCat} (hT : IsLaxGrayTensor term2Cat arrow2Cat T) :
    Nonempty (StrictTwoCatIso T arrow2Cat) := by
  rcases hT with ⟨φ₁, hnat₁⟩
  rcases isLaxGrayTensor_term_arrow with ⟨φ₂, hnat₂⟩
  let ψ (E : StrictTwoCat) : StrictTwoFunctor T E ≃ StrictTwoFunctor arrow2Cat E :=
    (φ₁ E (funLaxArrow E) (funLaxArrowSpec E)).trans
      (φ₂ E (funLaxArrow E) (funLaxArrowSpec E)).symm
  have hψ : ∀ (E E' : StrictTwoCat) (K : StrictTwoFunctor E E') (H : StrictTwoFunctor T E),
      ψ E' (compStrictTwoFunctor K H) = compStrictTwoFunctor K (ψ E H) := by
    intro E E' K H
    dsimp only [ψ, Equiv.trans_apply]
    rw [hnat₁ E E' _ _ _ _ K (postcompFunLaxArrow K) (isPostcompFunLax_arrow K) H]
    apply (φ₂ E' (funLaxArrow E') (funLaxArrowSpec E')).injective
    rw [Equiv.apply_symm_apply]
    rw [hnat₂ E E' _ _ _ _ K (postcompFunLaxArrow K) (isPostcompFunLax_arrow K)]
    rw [Equiv.apply_symm_apply]
  have hψ_symm : ∀ (E E' : StrictTwoCat) (K : StrictTwoFunctor E E')
      (H : StrictTwoFunctor arrow2Cat E),
      (ψ E').symm (compStrictTwoFunctor K H) = compStrictTwoFunctor K ((ψ E).symm H) := by
    intro E E' K H
    apply (ψ E').injective
    rw [Equiv.apply_symm_apply, hψ, Equiv.apply_symm_apply]
  let f : StrictTwoFunctor arrow2Cat T := ψ T (idStrictTwoFunctor T)
  let g : StrictTwoFunctor T arrow2Cat := (ψ arrow2Cat).symm (idStrictTwoFunctor arrow2Cat)
  refine ⟨⟨g, f, ?_, ?_⟩⟩
  · have h1 := hψ_symm arrow2Cat T f (idStrictTwoFunctor arrow2Cat)
    rw [compStrictTwoFunctor_id_right] at h1
    rw [← h1]
    dsimp only [f]
    exact (ψ T).symm_apply_apply (idStrictTwoFunctor T)
  · have h2 := hψ T arrow2Cat g (idStrictTwoFunctor T)
    rw [compStrictTwoFunctor_id_right] at h2
    rw [← h2]
    dsimp only [g]
    exact (ψ arrow2Cat).apply_symm_apply (idStrictTwoFunctor arrow2Cat)

/-! ### Section 4: Counting `IsoHom P₁ a a` (always 2 or 4) -/

lemma pseudofunctor_bool_id_eq {T : StrictTwoCat} (F : Pseudofunctor T boolMon2Cat) (t : T.Obj) :
    F.map1 (T.id1 t) = true :=
  (boolMon2Cat_twoIso_eq (F.unitor t)).symm

/-- For any object `a` of `P₁` (realizing `PsFun_pseudo(T, boolMon2Cat)` where `T ≅ arrow2Cat`),
    `IsoHom P₁ a a` is in bijection with `Fin 2` or `Fin 4`. -/
lemma count_isoHom_P1 {T P₁ : StrictTwoCat}
    (iso : StrictTwoCatIso T arrow2Cat)
    (s₁ : PsFunPseudoSpec T boolMon2Cat P₁) (a : P₁.Obj) :
    (∃ f : Fin 2 → IsoHom P₁ a a, Function.Bijective f) ∨
    (∃ f : Fin 4 → IsoHom P₁ a a, Function.Bijective f) := by
  let F : Pseudofunctor T boolMon2Cat := s₁.objEquiv a
  let t0 : T.Obj := iso.invFun.obj false
  let t1 : T.Obj := iso.invFun.obj true
  let v : Bool := F.map1 (iso.invFun.map1 arrowGen)
  have hlr_obj : ∀ t : T.Obj, iso.invFun.obj (iso.toFun.obj t) = t := fun t =>
    congrFun (congrArg StrictTwoFunctor.obj iso.left_inv) t
  have hrl_obj : ∀ b : Bool, iso.toFun.obj (iso.invFun.obj b) = b := fun b =>
    congrFun (congrArg StrictTwoFunctor.obj iso.right_inv) b
  have hmap_bool : ∀ (x y : Bool) (_ : (v && x) = (y && v)) {ta tb : T.Obj} (f : T.Hom ta tb),
      (F.map1 f && cond (iso.toFun.obj ta) y x) =
        (cond (iso.toFun.obj tb) y x && F.map1 f) := by
    intro x y hxy ta tb f
    have h_hom : ∀ (b1 b2 : Bool) (e1 : iso.toFun.obj ta = b1) (e2 : iso.toFun.obj tb = b2),
        (F.map1 f && cond b1 y x) = (cond b2 y x && F.map1 f) := by
      intro b1 b2 e1 e2
      cases b1 <;> cases b2
      · have hta : ta = tb := by rw [← hlr_obj ta, ← hlr_obj tb, e1, e2]
        cases hta
        have hf1 : f = T.id1 ta := by
          apply strictTwoCatIso_map1_inj iso
          have hmap : iso.toFun.map1 f = iso.toFun.map1 (T.id1 ta) := by
            rw [iso.toFun.map1_id]; exact plift_eq _ _
          exact congrArg iso.invFun.map1 hmap
        dsimp only [cond]
        rw [hf1, pseudofunctor_bool_id_eq F ta, Bool.true_and, Bool.and_true]
      · have hta : ta = t0 := by rw [← hlr_obj ta, e1]
        have htb : tb = t1 := by rw [← hlr_obj tb, e2]
        cases hta; cases htb
        have hf1 : f = iso.invFun.map1 arrowGen := by
          apply strictTwoCatIso_map1_inj iso
          have hmap : iso.toFun.map1 f = iso.toFun.map1 (iso.invFun.map1 arrowGen) := plift_eq _ _
          exact congrArg iso.invFun.map1 hmap
        dsimp only [cond]
        rw [hf1]; exact hxy
      · have g := iso.toFun.map1 f
        rw [e1, e2] at g
        exact False.elim (Bool.noConfusion (g.down rfl))
      · have hta : ta = tb := by rw [← hlr_obj ta, ← hlr_obj tb, e1, e2]
        cases hta
        have hf1 : f = T.id1 ta := by
          apply strictTwoCatIso_map1_inj iso
          have hmap : iso.toFun.map1 f = iso.toFun.map1 (T.id1 ta) := by
            rw [iso.toFun.map1_id]; exact plift_eq _ _
          exact congrArg iso.invFun.map1 hmap
        dsimp only [cond]
        rw [hf1, pseudofunctor_bool_id_eq F ta, Bool.true_and, Bool.and_true]
    exact h_hom (iso.toFun.obj ta) (iso.toFun.obj tb) rfl rfl
  let mkNat (x y : Bool) (hxy : (v && x) = (y && v)) : PseudoNatTrans F F :=
    { app := fun t => cond (iso.toFun.obj t) y x
      nat := fun f => ⟨fun h => by
        change (cond (iso.toFun.obj _) y x && F.map1 f) = true
        rw [← hmap_bool x y hxy f]; exact h⟩
      nat_two := fun _ => boolMon2Cat_two_subsingleton _ _
      nat_id := fun _ => boolMon2Cat_two_subsingleton _ _
      nat_comp := fun _ _ => boolMon2Cat_two_subsingleton _ _
      nat_inv := fun f => ⟨fun h => by
        change (F.map1 f && cond (iso.toFun.obj _) y x) = true
        rw [hmap_bool x y hxy f]; exact h⟩
      nat_inv_left := fun _ => boolMon2Cat_two_subsingleton _ _
      nat_inv_right := fun _ => boolMon2Cat_two_subsingleton _ _ }
  have heval_eq : ∀ (η θ : P₁.Hom a a),
      Nonempty (TwoIso P₁ η θ) ↔
        ((s₁.homEquiv a a η).app t0 = (s₁.homEquiv a a θ).app t0 ∧
         (s₁.homEquiv a a η).app t1 = (s₁.homEquiv a a θ).app t1) := by
    intro η θ
    constructor
    · rintro ⟨u⟩
      have hcomp : ∀ t : T.Obj, (s₁.homEquiv a a η).app t = (s₁.homEquiv a a θ).app t := by
        intro t
        apply boolMon2Cat_twoIso_eq
        refine
          { hom := (s₁.twoEquiv η θ u.hom).app t
            inv := (s₁.twoEquiv θ η u.inv).app t
            inv_hom := by
              rw [← s₁.twoEquiv_vcomp u.inv u.hom t, u.inv_hom, s₁.twoEquiv_id η t]
            hom_inv := by
              rw [← s₁.twoEquiv_vcomp u.hom u.inv t, u.hom_inv, s₁.twoEquiv_id θ t] }
      exact ⟨hcomp t0, hcomp t1⟩
    · rintro ⟨h0, h1⟩
      have hall : ∀ t : T.Obj, (s₁.homEquiv a a η).app t = (s₁.homEquiv a a θ).app t := by
        intro t
        rw [← hlr_obj t]
        cases iso.toFun.obj t
        · exact h0
        · exact h1
      let m : Modification (s₁.homEquiv a a η).toLaxNatTrans (s₁.homEquiv a a θ).toLaxNatTrans :=
        { app := fun t => ⟨fun h => by rw [← hall t]; exact h⟩
          naturality := fun _ => boolMon2Cat_two_subsingleton _ _ }
      let m' : Modification (s₁.homEquiv a a θ).toLaxNatTrans (s₁.homEquiv a a η).toLaxNatTrans :=
        { app := fun t => ⟨fun h => by rw [hall t]; exact h⟩
          naturality := fun _ => boolMon2Cat_two_subsingleton _ _ }
      refine ⟨{ hom := (s₁.twoEquiv η θ).symm m
                inv := (s₁.twoEquiv θ η).symm m'
                inv_hom := ?_
                hom_inv := ?_ }⟩
      · apply (s₁.twoEquiv η η).injective
        cases s₁.twoEquiv η η (P₁.vcomp ((s₁.twoEquiv θ η).symm m') ((s₁.twoEquiv η θ).symm m))
        cases s₁.twoEquiv η η (P₁.id2 η)
        congr 1; funext t; exact boolMon2Cat_two_subsingleton _ _
      · apply (s₁.twoEquiv θ θ).injective
        cases s₁.twoEquiv θ θ (P₁.vcomp ((s₁.twoEquiv η θ).symm m) ((s₁.twoEquiv θ η).symm m'))
        cases s₁.twoEquiv θ θ (P₁.id2 θ)
        congr 1; funext t; exact boolMon2Cat_two_subsingleton _ _
  have hcond : ∀ η : P₁.Hom a a,
      (v && (s₁.homEquiv a a η).app t0) = ((s₁.homEquiv a a η).app t1 && v) := by
    intro η
    let η' := s₁.homEquiv a a η
    exact boolMon2Cat_twoIso_eq
      { hom := η'.nat (iso.invFun.map1 arrowGen)
        inv := η'.nat_inv (iso.invFun.map1 arrowGen)
        inv_hom := η'.nat_inv_left _
        hom_inv := η'.nat_inv_right _ }
  have hmk_t0 : ∀ x y hxy, (mkNat x y hxy).app t0 = x := by
    intro x y hxy; dsimp only [mkNat, t0]; rw [hrl_obj false]; rfl
  have hmk_t1 : ∀ x y hxy, (mkNat x y hxy).app t1 = y := by
    intro x y hxy; dsimp only [mkNat, t1]; rw [hrl_obj true]; rfl
  let dec : IsoHom P₁ a a → Bool × Bool :=
    isoHomLift (fun η => ((s₁.homEquiv a a η).app t0, (s₁.homEquiv a a η).app t1))
      (fun _ _ h => Prod.ext ((heval_eq _ _).mp h).1 ((heval_eq _ _).mp h).2)
  cases hv : v
  · -- v = false: 4 isomorphism classes
    right
    let toQ (x y : Bool) : IsoHom P₁ a a :=
      Quotient.mk (isoSetoid P₁ a a) ((s₁.homEquiv a a).symm (mkNat x y (by rw [hv, Bool.false_and, Bool.and_false])))
    let toPair : Fin 4 → Bool × Bool := fun i =>
      match i.val with
      | 0 => (false, false)
      | 1 => (false, true)
      | 2 => (true, false)
      | _ => (true, true)
    let f : Fin 4 → IsoHom P₁ a a := fun i => toQ (toPair i).1 (toPair i).2
    have hdec_f : ∀ i : Fin 4, dec (f i) = toPair i := by
      intro i
      dsimp only [dec, f, toQ, isoHomLift]
      have hxy : (v && (toPair i).1) = ((toPair i).2 && v) := by rw [hv, Bool.false_and, Bool.and_false]
      change (((s₁.homEquiv a a) ((s₁.homEquiv a a).symm (mkNat (toPair i).1 (toPair i).2 hxy))).app t0,
              ((s₁.homEquiv a a) ((s₁.homEquiv a a).symm (mkNat (toPair i).1 (toPair i).2 hxy))).app t1) = toPair i
      rw [Equiv.apply_symm_apply, hmk_t0 _ _ hxy, hmk_t1 _ _ hxy]; rfl
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      have hp : toPair i = toPair j := by rw [← hdec_f i, ← hdec_f j, hij]
      have hinj : ∀ a b : Fin 4, toPair a = toPair b → a = b := by decide
      exact hinj i j hp
    · intro q
      refine Quotient.inductionOn q (fun η => ?_)
      cases hx : (s₁.homEquiv a a η).app t0 <;> cases hy : (s₁.homEquiv a a η).app t1
      · refine ⟨⟨0, by decide⟩, ?_⟩
        exact isoHom_sound ((heval_eq _ _).mpr
          ⟨by simp only [Equiv.apply_symm_apply, hmk_t0, hx]; rfl,
           by simp only [Equiv.apply_symm_apply, hmk_t1, hy]; rfl⟩)
      · refine ⟨⟨1, by decide⟩, ?_⟩
        exact isoHom_sound ((heval_eq _ _).mpr
          ⟨by simp only [Equiv.apply_symm_apply, hmk_t0, hx]; rfl,
           by simp only [Equiv.apply_symm_apply, hmk_t1, hy]; rfl⟩)
      · refine ⟨⟨2, by decide⟩, ?_⟩
        exact isoHom_sound ((heval_eq _ _).mpr
          ⟨by simp only [Equiv.apply_symm_apply, hmk_t0, hx]; rfl,
           by simp only [Equiv.apply_symm_apply, hmk_t1, hy]; rfl⟩)
      · refine ⟨⟨3, by decide⟩, ?_⟩
        exact isoHom_sound ((heval_eq _ _).mpr
          ⟨by simp only [Equiv.apply_symm_apply, hmk_t0, hx]; rfl,
           by simp only [Equiv.apply_symm_apply, hmk_t1, hy]; rfl⟩)
  · -- v = true: 2 isomorphism classes
    left
    let toQ (x : Bool) : IsoHom P₁ a a :=
      Quotient.mk (isoSetoid P₁ a a) ((s₁.homEquiv a a).symm (mkNat x x (by rw [hv, Bool.true_and, Bool.and_true])))
    let toBool : Fin 2 → Bool := fun i =>
      match i.val with
      | 0 => false
      | _ => true
    let f : Fin 2 → IsoHom P₁ a a := fun i => toQ (toBool i)
    have hdec_f : ∀ i : Fin 2, (dec (f i)).1 = toBool i := by
      intro i
      dsimp only [dec, f, toQ, isoHomLift]
      have hxy : (v && toBool i) = (toBool i && v) := by rw [hv, Bool.true_and, Bool.and_true]
      change ((s₁.homEquiv a a) ((s₁.homEquiv a a).symm (mkNat (toBool i) (toBool i) hxy))).app t0 = toBool i
      rw [Equiv.apply_symm_apply, hmk_t0 _ _ hxy]
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      have hp : toBool i = toBool j := by rw [← hdec_f i, ← hdec_f j, hij]
      have hinj : ∀ a b : Fin 2, toBool a = toBool b → a = b := by decide
      exact hinj i j hp
    · intro q
      refine Quotient.inductionOn q (fun η => ?_)
      have hc := hcond η
      erw [hv, Bool.true_and, Bool.and_true] at hc
      cases hx : (s₁.homEquiv a a η).app t0
      · have hy : (s₁.homEquiv a a η).app t1 = false := by rw [← hc, hx]
        refine ⟨⟨0, by decide⟩, ?_⟩
        exact isoHom_sound ((heval_eq _ _).mpr
          ⟨by simp only [Equiv.apply_symm_apply, hmk_t0, hx]; rfl,
           by simp only [Equiv.apply_symm_apply, hmk_t1, hy]; rfl⟩)
      · have hy : (s₁.homEquiv a a η).app t1 = true := by rw [← hc, hx]
        refine ⟨⟨1, by decide⟩, ?_⟩
        exact isoHom_sound ((heval_eq _ _).mpr
          ⟨by simp only [Equiv.apply_symm_apply, hmk_t0, hx]; rfl,
           by simp only [Equiv.apply_symm_apply, hmk_t1, hy]; rfl⟩)

/-! ### Section 5: Counting `IsoHom P₃ b₀ b₀` (exactly 3) -/

/-- The constant pseudofunctor `arrow2Cat → boolMon2Cat` with value `true` on all 1-cells. -/
def constTruePseudo : Pseudofunctor arrow2Cat boolMon2Cat where
  obj _ := ()
  map1 _ := true
  map2 _ := ⟨fun h => h⟩
  map2_id _ := rfl
  map2_vcomp _ _ := rfl
  unitor _ := twoIsoRefl boolMon2Cat true
  compositor _ _ := twoIsoRefl boolMon2Cat true
  compositor_nat _ _ := plift_eq _ _
  assoc _ _ _ := plift_eq _ _
  left_unit _ := plift_eq _ _
  right_unit _ := plift_eq _ _

/-- Construct a `LaxNatTrans constTruePseudo constTruePseudo` from `x ≤ y`. -/
def mkLaxTrue (x y : Bool) (hxy : x = true → y = true) :
    LaxNatTrans constTruePseudo constTruePseudo where
  app := fun b => match b with | false => x | true => y
  nat := fun {a b} f => match a, b with
    | false, false => ⟨fun h => by dsimp only [boolMon2Cat, constTruePseudo] at h ⊢; rw [Bool.true_and] at h; rw [Bool.and_true]; exact h⟩
    | false, true => ⟨fun h => by dsimp only [boolMon2Cat, constTruePseudo] at h ⊢; rw [Bool.true_and] at h; rw [Bool.and_true]; exact hxy h⟩
    | true, false => False.elim (Bool.noConfusion (f.down rfl))
    | true, true => ⟨fun h => by dsimp only [boolMon2Cat, constTruePseudo] at h ⊢; rw [Bool.true_and] at h; rw [Bool.and_true]; exact h⟩
  nat_two _ := boolMon2Cat_two_subsingleton _ _
  nat_id _ := boolMon2Cat_two_subsingleton _ _
  nat_comp _ _ := boolMon2Cat_two_subsingleton _ _

lemma laxTrue_le {F : Pseudofunctor arrow2Cat boolMon2Cat} (hF : F = constTruePseudo)
    (l : LaxNatTrans F F) (hx : l.app false = true) : l.app true = true := by
  cases hF
  have hnat := l.nat arrowGen
  dsimp only [boolMon2Cat, constTruePseudo] at hnat
  have h1 : (true && l.app false) = true := by rw [hx]; rfl
  have h2 := hnat.down h1
  rw [Bool.and_true] at h2
  exact h2

/-- Construct a `PseudoNatTrans` from `strictToPseudo (constTermFunctor p₀)` to itself
    for any endomorphism `m : P₂.Hom p₀ p₀`. -/
def mkPseudoTerm {P₂ : StrictTwoCat} (p₀ : P₂.Obj) (m : P₂.Hom p₀ p₀) :
    PseudoNatTrans (strictToPseudo (constTermFunctor p₀)) (strictToPseudo (constTermFunctor p₀)) where
  app _ := m
  nat _ := castTwo (P₂.comp1_id_left m).symm (P₂.comp1_id_right m).symm (P₂.id2 m)
  nat_two _ := by
    simp only [strictToPseudo, constTermFunctor, P₂.hcomp_id, P₂.vcomp_id_left, P₂.vcomp_id_right]
  nat_id a := by
    cases a
    simp only [strictToPseudo, constTermFunctor, castTwo, P₂.hcomp_id, P₂.vcomp_id_left, P₂.vcomp_id_right]
  nat_comp g f := by
    cases g; cases f
    dsimp only [strictToPseudo, constTermFunctor]
    erw [castTwo_hcomp_left, castTwo_hcomp_right, P₂.hcomp_id, P₂.hcomp_id,
      castTwo_hcomp_left, castTwo_hcomp_right, P₂.hcomp_id, P₂.hcomp_id,
      castTwo_trans, castTwo_trans,
      vcomp_castTwo_id2_right, vcomp_castTwo_id2_left, vcomp_castTwo_id2_left,
      castTwo_trans, castTwo_trans, ← castTwo_id2 (P₂.comp1_id_left m),
      castTwo_trans, castTwo_trans]
  nat_inv _ := castTwo (P₂.comp1_id_right m).symm (P₂.comp1_id_left m).symm (P₂.id2 m)
  nat_inv_left _ := by
    change P₂.vcomp (castTwo (P₂.comp1_id_right m).symm (P₂.comp1_id_left m).symm (P₂.id2 m))
      (castTwo (P₂.comp1_id_left m).symm (P₂.comp1_id_right m).symm (P₂.id2 m)) =
      P₂.id2 (P₂.comp1 (P₂.id1 p₀) m)
    rw [vcomp_castTwo_id2_left, castTwo_trans]
    exact castTwo_id2 _
  nat_inv_right _ := by
    change P₂.vcomp (castTwo (P₂.comp1_id_left m).symm (P₂.comp1_id_right m).symm (P₂.id2 m))
      (castTwo (P₂.comp1_id_right m).symm (P₂.comp1_id_left m).symm (P₂.id2 m)) =
      P₂.id2 (P₂.comp1 m (P₂.id1 p₀))
    rw [vcomp_castTwo_id2_left, castTwo_trans]
    exact castTwo_id2 _

lemma mod_term_ext {P₂ : StrictTwoCat} {F : Pseudofunctor term2Cat P₂}
    {η θ : LaxNatTrans F F} {m₁ m₂ : Modification η θ}
    (h : m₁.app () = m₂.app ()) : m₁ = m₂ := by
  cases m₁; cases m₂; dsimp only at h
  congr 1; funext x; cases x; exact h

lemma cast_pseudoTerm_app {P₂ : StrictTwoCat} {p₀ : P₂.Obj}
    {F : Pseudofunctor term2Cat P₂} (hF : F = strictToPseudo (constTermFunctor p₀))
    (m : P₂.Hom p₀ p₀) :
    cast (by rw [hF]; rfl) ((cast (by rw [hF]) (mkPseudoTerm p₀ m) : PseudoNatTrans F F).app ()) = m := by
  cases hF; rfl

lemma cast_laxTrue_eval {G : Pseudofunctor arrow2Cat boolMon2Cat} (hG : G = constTruePseudo)
    (x y : Bool) (hxy : x = true → y = true) :
    ((cast (by rw [hG]) (mkLaxTrue x y hxy) : LaxNatTrans G G).app false,
     (cast (by rw [hG]) (mkLaxTrue x y hxy) : LaxNatTrans G G).app true) = (x, y) := by
  cases hG; rfl

/-- Every `P₃` (realizing `PsFun_pseudo(term2Cat, P₂)` where `P₂` realizes `PsFun_lax(arrow2Cat, boolMon2Cat)`)
    contains an object `b₀` whose `IsoHom P₃ b₀ b₀` is in bijection with `Fin 3`. -/
lemma count_isoHom_P3 {P₂ P₃ : StrictTwoCat}
    (s₂ : PsFunLaxSpec arrow2Cat boolMon2Cat P₂)
    (s₃ : PsFunPseudoSpec term2Cat P₂ P₃) :
    ∃ (b₀ : P₃.Obj) (g : IsoHom P₃ b₀ b₀ → Fin 3), Function.Bijective g := by
  let p₀ : P₂.Obj := s₂.objEquiv.symm constTruePseudo
  have hp₀ : s₂.objEquiv p₀ = constTruePseudo := s₂.objEquiv.apply_symm_apply constTruePseudo
  let cF : Pseudofunctor term2Cat P₂ := strictToPseudo (constTermFunctor p₀)
  let b₀ : P₃.Obj := s₃.objEquiv.symm cF
  have hb₀ : s₃.objEquiv b₀ = cF := s₃.objEquiv.apply_symm_apply cF
  let eval2 (m : P₂.Hom p₀ p₀) : Bool × Bool :=
    let l := s₂.homEquiv p₀ p₀ m
    (l.app false, l.app true)
  have heval2_le : ∀ m : P₂.Hom p₀ p₀, (eval2 m).1 = true → (eval2 m).2 = true := fun m hx =>
    laxTrue_le hp₀ (s₂.homEquiv p₀ p₀ m) hx
  have htwo2 : ∀ m₁ m₂ : P₂.Hom p₀ p₀,
      Nonempty (TwoIso P₂ m₁ m₂) ↔ eval2 m₁ = eval2 m₂ := by
    intro m₁ m₂
    constructor
    · rintro ⟨u⟩
      have hcomp : ∀ b : Bool, (s₂.homEquiv p₀ p₀ m₁).app b = (s₂.homEquiv p₀ p₀ m₂).app b := by
        intro b
        apply boolMon2Cat_twoIso_eq
        refine
          { hom := (s₂.twoEquiv m₁ m₂ u.hom).app b
            inv := (s₂.twoEquiv m₂ m₁ u.inv).app b
            inv_hom := by
              rw [← s₂.twoEquiv_vcomp u.inv u.hom b, u.inv_hom, s₂.twoEquiv_id m₁ b]
            hom_inv := by
              rw [← s₂.twoEquiv_vcomp u.hom u.inv b, u.hom_inv, s₂.twoEquiv_id m₂ b] }
      exact Prod.ext (hcomp false) (hcomp true)
    · intro heq
      have h0 : (s₂.homEquiv p₀ p₀ m₁).app false = (s₂.homEquiv p₀ p₀ m₂).app false :=
        congrArg Prod.fst heq
      have h1 : (s₂.homEquiv p₀ p₀ m₁).app true = (s₂.homEquiv p₀ p₀ m₂).app true :=
        congrArg Prod.snd heq
      have hall : ∀ b : Bool, (s₂.homEquiv p₀ p₀ m₁).app b = (s₂.homEquiv p₀ p₀ m₂).app b := by
        intro b; cases b <;> assumption
      let mod1 : Modification (s₂.homEquiv p₀ p₀ m₁) (s₂.homEquiv p₀ p₀ m₂) :=
        { app := fun b => ⟨fun h => by rw [← hall b]; exact h⟩
          naturality := fun _ => boolMon2Cat_two_subsingleton _ _ }
      let mod2 : Modification (s₂.homEquiv p₀ p₀ m₂) (s₂.homEquiv p₀ p₀ m₁) :=
        { app := fun b => ⟨fun h => by rw [hall b]; exact h⟩
          naturality := fun _ => boolMon2Cat_two_subsingleton _ _ }
      refine ⟨{ hom := (s₂.twoEquiv m₁ m₂).symm mod1
                inv := (s₂.twoEquiv m₂ m₁).symm mod2
                inv_hom := ?_
                hom_inv := ?_ }⟩
      · apply (s₂.twoEquiv m₁ m₁).injective
        cases s₂.twoEquiv m₁ m₁ (P₂.vcomp ((s₂.twoEquiv m₂ m₁).symm mod2) ((s₂.twoEquiv m₁ m₂).symm mod1))
        cases s₂.twoEquiv m₁ m₁ (P₂.id2 m₁)
        congr 1; funext b; exact boolMon2Cat_two_subsingleton _ _
      · apply (s₂.twoEquiv m₂ m₂).injective
        cases s₂.twoEquiv m₂ m₂ (P₂.vcomp ((s₂.twoEquiv m₁ m₂).symm mod1) ((s₂.twoEquiv m₂ m₁).symm mod2))
        cases s₂.twoEquiv m₂ m₂ (P₂.id2 m₂)
        congr 1; funext b; exact boolMon2Cat_two_subsingleton _ _
  have hobj_eq : (s₃.objEquiv b₀).obj () = p₀ := by rw [hb₀]; rfl
  let app3 (η : P₃.Hom b₀ b₀) : P₂.Hom p₀ p₀ :=
    cast (by rw [hobj_eq]) ((s₃.homEquiv b₀ b₀ η).app ())
  have htwo3 : ∀ η₁ η₂ : P₃.Hom b₀ b₀,
      Nonempty (TwoIso P₃ η₁ η₂) ↔ Nonempty (TwoIso P₂ (app3 η₁) (app3 η₂)) := by
    intro η₁ η₂
    constructor
    · rintro ⟨u⟩
      have hu : Nonempty (TwoIso P₂ ((s₃.homEquiv b₀ b₀ η₁).app ()) ((s₃.homEquiv b₀ b₀ η₂).app ())) :=
        ⟨{ hom := (s₃.twoEquiv η₁ η₂ u.hom).app ()
           inv := (s₃.twoEquiv η₂ η₁ u.inv).app ()
           inv_hom := by
             rw [← s₃.twoEquiv_vcomp u.inv u.hom (), u.inv_hom, s₃.twoEquiv_id η₁ ()]
           hom_inv := by
             rw [← s₃.twoEquiv_vcomp u.hom u.inv (), u.hom_inv, s₃.twoEquiv_id η₂ ()] }⟩
      exact (twoIso_cast_iff hobj_eq _ _).mp hu
    · intro hu
      have ⟨hu'⟩ := (twoIso_cast_iff hobj_eq _ _).mpr hu
      have hmod : ∃ (m12 : Modification (s₃.homEquiv b₀ b₀ η₁).toLaxNatTrans (s₃.homEquiv b₀ b₀ η₂).toLaxNatTrans)
                    (m21 : Modification (s₃.homEquiv b₀ b₀ η₂).toLaxNatTrans (s₃.homEquiv b₀ b₀ η₁).toLaxNatTrans),
                    P₂.vcomp (m21.app ()) (m12.app ()) = P₂.id2 ((s₃.homEquiv b₀ b₀ η₁).app ()) ∧
                    P₂.vcomp (m12.app ()) (m21.app ()) = P₂.id2 ((s₃.homEquiv b₀ b₀ η₂).app ()) := by
        have hstep : ∀ (F : Pseudofunctor term2Cat P₂) (_ : F = cF)
            (t₁ t₂ : PseudoNatTrans F F) (v : TwoIso P₂ (t₁.app ()) (t₂.app ())),
            ∃ (m12 : Modification t₁.toLaxNatTrans t₂.toLaxNatTrans)
              (m21 : Modification t₂.toLaxNatTrans t₁.toLaxNatTrans),
              P₂.vcomp (m21.app ()) (m12.app ()) = P₂.id2 (t₁.app ()) ∧
              P₂.vcomp (m12.app ()) (m21.app ()) = P₂.id2 (t₂.app ()) := by
          intro F hF t₁ t₂ v
          cases hF
          have hnat_eq : ∀ (t : PseudoNatTrans cF cF),
              t.nat () = castTwo (P₂.comp1_id_left (t.app ())).symm
                (P₂.comp1_id_right (t.app ())).symm (P₂.id2 (t.app ())) := by
            intro t
            have h := t.nat_id ()
            dsimp only [cF, strictToPseudo, constTermFunctor] at h
            simp only [castTwo, P₂.hcomp_id, P₂.vcomp_id_left, P₂.vcomp_id_right] at h
            exact h
          have hsq : ∀ {s₁' s₂' : PseudoNatTrans cF cF} (α : P₂.Two (s₁'.app ()) (s₂'.app ())),
              P₂.vcomp (P₂.hcomp α (P₂.id2 (P₂.id1 p₀))) (s₁'.nat ()) =
                P₂.vcomp (s₂'.nat ()) (P₂.hcomp (P₂.id2 (P₂.id1 p₀)) α) := by
            intro s₁' s₂' α
            rw [hnat_eq s₁', hnat_eq s₂']
            erw [vcomp_castTwo_id2_right, vcomp_castTwo_id2_left]
            have hL := hcomp_id_right_cast α
            have hR := hcomp_id_left_cast α
            have hEq : castTwo (P₂.comp1_id_right (s₁'.app ())) (P₂.comp1_id_right (s₂'.app ()))
                (P₂.hcomp α (P₂.id2 (P₂.id1 p₀))) =
              castTwo (P₂.comp1_id_left (s₁'.app ())) (P₂.comp1_id_left (s₂'.app ()))
                (P₂.hcomp (P₂.id2 (P₂.id1 p₀)) α) := hL.trans hR.symm
            have hCast := congrArg (castTwo (P₂.comp1_id_left (s₁'.app ())).symm
              (P₂.comp1_id_right (s₂'.app ())).symm) hEq
            erw [castTwo_trans, castTwo_trans] at hCast
            exact hCast
          exact ⟨{ app := fun x => by cases x; exact v.hom, naturality := fun {a b} f => by cases a; cases b; cases f; exact hsq v.hom },
                 { app := fun x => by cases x; exact v.inv, naturality := fun {a b} f => by cases a; cases b; cases f; exact hsq v.inv },
                 v.inv_hom, v.hom_inv⟩
        exact hstep (s₃.objEquiv b₀) hb₀ (s₃.homEquiv b₀ b₀ η₁) (s₃.homEquiv b₀ b₀ η₂) hu'
      rcases hmod with ⟨m12, m21, hinv1, hinv2⟩
      refine ⟨{ hom := (s₃.twoEquiv η₁ η₂).symm m12
                inv := (s₃.twoEquiv η₂ η₁).symm m21
                inv_hom := ?_
                hom_inv := ?_ }⟩
      · apply (s₃.twoEquiv η₁ η₁).injective
        apply mod_term_ext
        rw [s₃.twoEquiv_vcomp _ _ (), s₃.twoEquiv_id _ ()]
        have hm1 : (s₃.twoEquiv η₂ η₁ ((s₃.twoEquiv η₂ η₁).symm m21)).app () = m21.app () :=
          congrArg (fun m => Modification.app m ()) (Equiv.apply_symm_apply (s₃.twoEquiv η₂ η₁) m21)
        have hm2 : (s₃.twoEquiv η₁ η₂ ((s₃.twoEquiv η₁ η₂).symm m12)).app () = m12.app () :=
          congrArg (fun m => Modification.app m ()) (Equiv.apply_symm_apply (s₃.twoEquiv η₁ η₂) m12)
        rw [hm1, hm2, hinv1]
      · apply (s₃.twoEquiv η₂ η₂).injective
        apply mod_term_ext
        rw [s₃.twoEquiv_vcomp _ _ (), s₃.twoEquiv_id _ ()]
        have hm1 : (s₃.twoEquiv η₁ η₂ ((s₃.twoEquiv η₁ η₂).symm m12)).app () = m12.app () :=
          congrArg (fun m => Modification.app m ()) (Equiv.apply_symm_apply (s₃.twoEquiv η₁ η₂) m12)
        have hm2 : (s₃.twoEquiv η₂ η₁ ((s₃.twoEquiv η₂ η₁).symm m21)).app () = m21.app () :=
          congrArg (fun m => Modification.app m ()) (Equiv.apply_symm_apply (s₃.twoEquiv η₂ η₁) m21)
        rw [hm1, hm2, hinv2]
  let enc (p : Bool × Bool) : Fin 3 :=
    match p with
    | (false, false) => ⟨0, by decide⟩
    | (false, true)  => ⟨1, by decide⟩
    | (true, true)   => ⟨2, by decide⟩
    | (true, false)  => ⟨0, by decide⟩
  let g : IsoHom P₃ b₀ b₀ → Fin 3 :=
    isoHomLift (fun η => enc (eval2 (app3 η))) (fun η₁ η₂ h => by
      have h2 := (htwo2 _ _).mp ((htwo3 η₁ η₂).mp h)
      rw [h2])
  let mkHom3 (x y : Bool) (hxy : x = true → y = true) : P₃.Hom b₀ b₀ :=
    let l : LaxNatTrans (s₂.objEquiv p₀) (s₂.objEquiv p₀) :=
      cast (by rw [hp₀]) (mkLaxTrue x y hxy)
    let m : P₂.Hom p₀ p₀ := (s₂.homEquiv p₀ p₀).symm l
    let τ : PseudoNatTrans (s₃.objEquiv b₀) (s₃.objEquiv b₀) :=
      cast (by rw [hb₀]) (mkPseudoTerm p₀ m)
    (s₃.homEquiv b₀ b₀).symm τ
  have hmkHom3_eval : ∀ x y hxy, eval2 (app3 (mkHom3 x y hxy)) = (x, y) := by
    intro x y hxy
    have h1 : app3 (mkHom3 x y hxy) =
        (s₂.homEquiv p₀ p₀).symm (cast (by rw [hp₀]) (mkLaxTrue x y hxy)) := by
      dsimp only [mkHom3, app3]
      have heq := Equiv.apply_symm_apply (s₃.homEquiv b₀ b₀)
        (cast (by rw [hb₀]) (mkPseudoTerm p₀ ((s₂.homEquiv p₀ p₀).symm (cast (by rw [hp₀]) (mkLaxTrue x y hxy)))))
      rw [heq]
      exact cast_pseudoTerm_app hb₀ _
    rw [h1]
    dsimp only [eval2]
    have heq2 := Equiv.apply_symm_apply (s₂.homEquiv p₀ p₀) (cast (by rw [hp₀]) (mkLaxTrue x y hxy))
    rw [heq2]
    exact cast_laxTrue_eval hp₀ x y hxy
  refine ⟨b₀, g, ?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun η₁ η₂ h => ?_) hq
    have hle1 := heval2_le (app3 η₁)
    have hle2 := heval2_le (app3 η₂)
    have heq : eval2 (app3 η₁) = eval2 (app3 η₂) := by
      cases h1 : eval2 (app3 η₁) with | mk x1 y1 =>
      cases h2 : eval2 (app3 η₂) with | mk x2 y2 =>
      rw [h1] at hle1; rw [h2] at hle2
      change enc (eval2 (app3 η₁)) = enc (eval2 (app3 η₂)) at h
      rw [h1, h2] at h
      cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;>
        first
        | rfl
        | exact False.elim (Bool.noConfusion (hle1 rfl))
        | exact False.elim (Bool.noConfusion (hle2 rfl))
        | exact False.elim (by cases h)
    exact isoHom_sound ((htwo3 η₁ η₂).mpr ((htwo2 _ _).mpr heq))
  · intro k
    rcases k with ⟨k, hk⟩
    match k with
    | 0 =>
      refine ⟨Quotient.mk (isoSetoid P₃ b₀ b₀) (mkHom3 false false (fun h => Bool.noConfusion h)), ?_⟩
      change enc (eval2 (app3 (mkHom3 false false _))) = ⟨0, hk⟩
      rw [hmkHom3_eval]
    | 1 =>
      refine ⟨Quotient.mk (isoSetoid P₃ b₀ b₀) (mkHom3 false true (fun _ => rfl)), ?_⟩
      change enc (eval2 (app3 (mkHom3 false true _))) = ⟨1, hk⟩
      rw [hmkHom3_eval]
    | 2 =>
      refine ⟨Quotient.mk (isoSetoid P₃ b₀ b₀) (mkHom3 true true (fun _ => rfl)), ?_⟩
      change enc (eval2 (app3 (mkHom3 true true _))) = ⟨2, hk⟩
      rw [hmkHom3_eval]
    | n + 3 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right hk))

/-! ### Section 6: Finite pigeonhole contradictions & main theorem -/

lemma no_bijection_fin2_fin3 (f : Fin 2 → Fin 3) (hf : Function.Bijective f) : False := by
  have ⟨⟨i0, h0⟩, hi0⟩ := hf.2 ⟨0, by decide⟩
  have ⟨⟨i1, h1⟩, hi1⟩ := hf.2 ⟨1, by decide⟩
  have ⟨⟨i2, h2⟩, hi2⟩ := hf.2 ⟨2, by decide⟩
  have h01 : i0 ≠ i1 := fun h => by subst h; rw [hi1] at hi0; cases hi0
  have h02 : i0 ≠ i2 := fun h => by subst h; rw [hi2] at hi0; cases hi0
  have h12 : i1 ≠ i2 := fun h => by subst h; rw [hi2] at hi1; cases hi1
  match i0, i1, i2 with
  | 0, 0, _ => exact h01 rfl
  | 0, _, 0 => exact h02 rfl
  | _, 0, 0 => exact h12 rfl
  | 1, 1, _ => exact h01 rfl
  | 1, _, 1 => exact h02 rfl
  | _, 1, 1 => exact h12 rfl
  | n + 2, _, _ => exact Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h0)
  | _, n + 2, _ => exact Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h1)
  | _, _, n + 2 => exact Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h2)

lemma no_bijection_fin4_fin3 (f : Fin 4 → Fin 3) (hf : Function.Bijective f) : False := by
  have h01 : (f ⟨0, by decide⟩).val ≠ (f ⟨1, by decide⟩).val := fun h => by
    have := hf.1 (Fin.ext h); cases this
  have h02 : (f ⟨0, by decide⟩).val ≠ (f ⟨2, by decide⟩).val := fun h => by
    have := hf.1 (Fin.ext h); cases this
  have h03 : (f ⟨0, by decide⟩).val ≠ (f ⟨3, by decide⟩).val := fun h => by
    have := hf.1 (Fin.ext h); cases this
  have h12 : (f ⟨1, by decide⟩).val ≠ (f ⟨2, by decide⟩).val := fun h => by
    have := hf.1 (Fin.ext h); cases this
  have h13 : (f ⟨1, by decide⟩).val ≠ (f ⟨3, by decide⟩).val := fun h => by
    have := hf.1 (Fin.ext h); cases this
  have h23 : (f ⟨2, by decide⟩).val ≠ (f ⟨3, by decide⟩).val := fun h => by
    have := hf.1 (Fin.ext h); cases this
  have b0 := (f ⟨0, by decide⟩).isLt
  have b1 := (f ⟨1, by decide⟩).isLt
  have b2 := (f ⟨2, by decide⟩).isLt
  have b3 := (f ⟨3, by decide⟩).isLt
  generalize (f ⟨0, by decide⟩).val = a0 at h01 h02 h03 b0
  generalize (f ⟨1, by decide⟩).val = a1 at h01 h12 h13 b1
  generalize (f ⟨2, by decide⟩).val = a2 at h02 h12 h23 b2
  generalize (f ⟨3, by decide⟩).val = a3 at h03 h13 h23 b3
  match a0, a1, a2, a3 with
  | 0, 0, _, _ => exact h01 rfl
  | 0, _, 0, _ => exact h02 rfl
  | 0, _, _, 0 => exact h03 rfl
  | _, 0, 0, _ => exact h12 rfl
  | _, 0, _, 0 => exact h13 rfl
  | _, _, 0, 0 => exact h23 rfl
  | 1, 1, _, _ => exact h01 rfl
  | 1, _, 1, _ => exact h02 rfl
  | 1, _, _, 1 => exact h03 rfl
  | _, 1, 1, _ => exact h12 rfl
  | _, 1, _, 1 => exact h13 rfl
  | _, _, 1, 1 => exact h23 rfl
  | 2, 2, _, _ => exact h01 rfl
  | 2, _, 2, _ => exact h02 rfl
  | 2, _, _, 2 => exact h03 rfl
  | _, 2, 2, _ => exact h12 rfl
  | _, 2, _, 2 => exact h13 rfl
  | _, _, 2, 2 => exact h23 rfl
  | n + 3, _, _, _ => exact Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right b0)
  | _, n + 3, _, _ => exact Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right b1)
  | _, _, n + 3, _ => exact Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right b2)
  | _, _, _, n + 3 => exact Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right b3)

end OMA.S_mo_96611_Proof

open OMA.S_mo_96611 OMA.S_mo_96611_Proof

theorem OMA.solution : type_of% @OMA.S_mo_96611.main := by
  refine ⟨term2Cat, arrow2Cat, boolMon2Cat, ⟨arrow2Cat, isLaxGrayTensor_term_arrow⟩, ?_⟩
  intro T P₁ P₂ P₃ hT s₁ s₂ s₃
  refine ⟨fun Φ => ?_⟩
  have ⟨iso⟩ := laxGray_yoneda_iso hT
  have ⟨b₀, g₃, hg₃⟩ := count_isoHom_P3 s₂ s₃
  have ⟨a, ⟨e⟩⟩ := Φ.ess_surj_obj b₀
  have hΦ := biequiv_isoHom_bijective Φ a
  have he := internalEquiv_isoHom_bijective e
  have hcomp : Function.Bijective (fun q : IsoHom P₁ a a =>
      g₃ (isoHomLift (fun f => Quotient.mk (isoSetoid P₃ b₀ b₀)
            (P₃.comp1 e.toFun (P₃.comp1 f e.invFun)))
          (fun _ _ ⟨u⟩ => isoHom_sound ⟨twoIsoHcomp (twoIsoRefl P₃ e.toFun)
            (twoIsoHcomp u (twoIsoRefl P₃ e.invFun))⟩)
        (isoHomLift (fun f => Quotient.mk (isoSetoid P₃ (Φ.functor.obj a) (Φ.functor.obj a))
            (Φ.functor.map1 f))
          (fun _ _ ⟨u⟩ => isoHom_sound ⟨twoIsoMap Φ.functor u⟩) q))) :=
    hg₃.comp (he.comp hΦ)
  rcases count_isoHom_P1 iso s₁ a with ⟨f₂, hf₂⟩ | ⟨f₄, hf₄⟩
  · exact no_bijection_fin2_fin3 _ (hcomp.comp hf₂)
  · exact no_bijection_fin4_fin3 _ (hcomp.comp hf₄)
