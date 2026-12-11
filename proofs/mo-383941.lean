import OMAStatements.S_mo_383941

/-!
# Proof of MathOverflow 383941: A bicategorical representation theorem

This file proves all five conjuncts of `OMA.S_mo_383941.main`:
1. In the OP's 2-object bicategory `OpEx` (objects `A, X`, 1-morphisms `ϕ, f : A ⟶ X`, 2-morphisms
   `α, β : ϕ ⟶ f`), `(X, 𝟙 X)` is not biterminal in `LaxSlice OpEx X`.
2. For the constant pseudopresheaf `constFin2` on `LocallyDiscrete PUnit` with value `Fin 2`,
   `(⟨unit⟩, 1)` is inc-lax terminal in `El constFin2`, yet `constFin2` is not birepresentable.
3. Since `LaxSlice (LocallyDiscrete (Fin 2)) ⟨1⟩ ≅ LocallyDiscrete (Fin 2) ≅ El constFin2` as
   strict bicategories (mapping `(⟨1⟩, 𝟙 ⟨1⟩)` to `⟨1⟩` to `(⟨unit⟩, 1)`), no strict-iso-invariant
   property `P` of objects of bicategories satisfies both conditions (1) and (2).
4. For every bicategory `C` and pseudopresheaf `F : Cᵒᵖ ⥤ᵖ Cat`, a 1-morphism `k` in `El F` is
   `El.proj F`-cartesian iff `k.cell` is an isomorphism in the fiber category.
5. `IsCartInitial (El.proj F) ⟨X, u⟩` holds iff the Yoneda functor `yonedaApp F X u A` is an
   equivalence for every `A : C`, yielding both (4) (via `ρ_`) and (5) (via `yonedaTrans`).
-/

namespace MO383941Proof

open CategoryTheory Bicategory Bicategory.Opposite Opposite Pseudofunctor OMA.S_mo_383941

/-! ## Part 1: Failure of biterminality in the lax slice `OpEx_{/X}` -/

/-- The 1-morphisms of the OP's 2-object bicategory (`false = A`, `true = X`). -/
private def OpExHom : Bool → Bool → Type
  | false, false => PUnit
  | true, true => PUnit
  | false, true => Bool
  | true, false => Empty

/-- Identity 1-morphism in `OpEx`. -/
private def opExId : ∀ a : Bool, OpExHom a a
  | false => PUnit.unit
  | true => PUnit.unit

/-- Composition of 1-morphisms in `OpEx`. -/
private def opExComp : ∀ {a b c : Bool}, OpExHom a b → OpExHom b c → OpExHom a c
  | false, false, false, _, _ => PUnit.unit
  | false, false, true, _, g => g
  | false, true, true, f, _ => f
  | true, true, true, _, _ => PUnit.unit
  | true, false, _, f, _ => f.elim
  | _, true, false, _, g => g.elim

/-- The 2-morphisms of `OpEx` (two parallel 2-cells `α, β : ϕ ⟶ f` on `false ⟶ true`). -/
private def OpExHom2 : ∀ {a b : Bool}, OpExHom a b → OpExHom a b → Type
  | false, false, _, _ => PUnit
  | true, true, _, _ => PUnit
  | false, true, false, false => PUnit
  | false, true, true, true => PUnit
  | false, true, false, true => Bool
  | false, true, true, false => Empty
  | true, false, f, _ => f.elim

/-- Identity 2-morphism in `OpEx`. -/
private def opExId2 : ∀ {a b : Bool} (f : OpExHom a b), OpExHom2 f f
  | false, false, _ => PUnit.unit
  | true, true, _ => PUnit.unit
  | false, true, false => PUnit.unit
  | false, true, true => PUnit.unit
  | true, false, f => f.elim

/-- Vertical composition of 2-morphisms in `OpEx`. -/
private def opExComp2 : ∀ {a b : Bool} {f g h : OpExHom a b},
    OpExHom2 f g → OpExHom2 g h → OpExHom2 f h
  | false, false, _, _, _, _, _ => PUnit.unit
  | true, true, _, _, _, _, _ => PUnit.unit
  | false, true, false, false, false, _, _ => PUnit.unit
  | false, true, false, false, true, _, β => β
  | false, true, false, true, true, α, _ => α
  | false, true, true, true, true, _, _ => PUnit.unit
  | false, true, false, true, false, _, β => β.elim
  | false, true, true, false, _, α, _ => α.elim
  | true, false, f, _, _, _, _ => f.elim

private theorem opExIdComp2 {a b : Bool} {f g : OpExHom a b} (α : OpExHom2 f g) :
    opExComp2 (opExId2 f) α = α := by
  cases a <;> cases b
  · cases α; rfl
  · cases f <;> cases g
    · cases α; rfl
    · rfl
    · exact α.elim
    · cases α; rfl
  · exact f.elim
  · cases α; rfl

private theorem opExCompId2 {a b : Bool} {f g : OpExHom a b} (α : OpExHom2 f g) :
    opExComp2 α (opExId2 g) = α := by
  cases a <;> cases b
  · cases α; rfl
  · cases f <;> cases g
    · cases α; rfl
    · rfl
    · exact α.elim
    · cases α; rfl
  · exact f.elim
  · cases α; rfl

private theorem opExAssoc2 {a b : Bool} {f g h k : OpExHom a b}
    (α : OpExHom2 f g) (β : OpExHom2 g h) (γ : OpExHom2 h k) :
    opExComp2 (opExComp2 α β) γ = opExComp2 α (opExComp2 β γ) := by
  cases a <;> cases b
  · rfl
  · cases f <;> cases g <;> cases h <;> cases k <;>
      first | rfl | exact α.elim | exact β.elim | exact γ.elim
  · exact f.elim
  · rfl

private instance opExHomCat (a b : Bool) : Category.{0} (OpExHom a b) where
  Hom := OpExHom2
  id := opExId2
  comp := opExComp2
  id_comp := opExIdComp2
  comp_id := opExCompId2
  assoc := opExAssoc2

private def opExWL : ∀ {a b c : Bool} (f : OpExHom a b) {g h : OpExHom b c},
    OpExHom2 g h → OpExHom2 (opExComp f g) (opExComp f h)
  | false, false, false, _, _, _, _ => PUnit.unit
  | false, false, true, _, _, _, η => η
  | false, true, true, f, _, _, _ => opExId2 f
  | true, true, true, _, _, _, _ => PUnit.unit
  | true, false, _, f, _, _, _ => f.elim
  | _, true, false, _, g, _, _ => g.elim

private def opExWR : ∀ {a b c : Bool} {f g : OpExHom a b},
    OpExHom2 f g → ∀ (h : OpExHom b c), OpExHom2 (opExComp f h) (opExComp g h)
  | false, false, false, _, _, _, _ => PUnit.unit
  | false, false, true, _, _, _, h => opExId2 h
  | false, true, true, _, _, η, _ => η
  | true, true, true, _, _, _, _ => PUnit.unit
  | true, false, _, f, _, _, _ => f.elim
  | _, true, false, _, _, _, h => h.elim

private theorem opExCompEq {a b c d : Bool} (f : OpExHom a b) (g : OpExHom b c)
    (h : OpExHom c d) : opExComp (opExComp f g) h = opExComp f (opExComp g h) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | exact f.elim | exact g.elim | exact h.elim

private theorem opExIdCompEq {a b : Bool} (f : OpExHom a b) : opExComp (opExId a) f = f := by
  cases a <;> cases b <;> first | rfl | exact f.elim

private theorem opExCompIdEq {a b : Bool} (f : OpExHom a b) : opExComp f (opExId b) = f := by
  cases a <;> cases b <;> first | rfl | exact f.elim

private def opExEqIso {a b : Bool} {f g : OpExHom a b} (h : f = g) :
    @Iso (OpExHom a b) (opExHomCat a b) f g :=
  @eqToIso (OpExHom a b) (opExHomCat a b) f g h

private theorem opExWLI {a b c : Bool} (f : OpExHom a b) (g : OpExHom b c) :
    opExWL f (opExId2 g) = opExId2 (opExComp f g) := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact f.elim | exact g.elim

private theorem opExWLC {a b c : Bool} (f : OpExHom a b) {g h i : OpExHom b c}
    (η : OpExHom2 g h) (θ : OpExHom2 h i) :
    opExWL f (opExComp2 η θ) = opExComp2 (opExWL f η) (opExWL f θ) := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact f.elim | exact g.elim | exact h.elim | exact i.elim |
      (cases f <;> exact (opExIdComp2 _).symm)

private theorem opExIWL {a b : Bool} {f g : OpExHom a b} (η : OpExHom2 f g) :
    opExWL (opExId a) η =
      opExComp2 (opExEqIso (opExIdCompEq f)).hom
        (opExComp2 η (opExEqIso (opExIdCompEq g)).inv) := by
  cases a <;> cases b <;>
    first | rfl | exact f.elim | (cases f <;> cases g <;> cases η <;> rfl)

private theorem opExCWL {a b c d : Bool} (f : OpExHom a b) (g : OpExHom b c)
    {h h' : OpExHom c d} (η : OpExHom2 h h') :
    opExWL (opExComp f g) η =
      opExComp2 (opExEqIso (opExCompEq f g h)).hom
        (opExComp2 (opExWL f (opExWL g η)) (opExEqIso (opExCompEq f g h')).inv) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | exact f.elim | exact g.elim | exact h.elim |
      (cases h <;> cases h' <;> cases η <;> rfl) |
      (cases g <;> cases h <;> cases h' <;> cases η <;> rfl) |
      (cases f <;> cases g <;> cases h <;> cases h' <;> cases η <;> rfl)

private def OpEx : Type := Bool

private theorem opExCWR {a b c : Bool} {f g h : OpExHom a b}
    (η : OpExHom2 f g) (θ : OpExHom2 g h) (i : OpExHom b c) :
    opExWR (opExComp2 η θ) i = opExComp2 (opExWR η i) (opExWR θ i) := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact f.elim | exact i.elim |
      (cases f; cases g; cases h; cases i <;> rfl)

private theorem opExWRI {a b : Bool} {f g : OpExHom a b} (η : OpExHom2 f g) :
    opExWR η (opExId b) =
      opExComp2 (opExEqIso (opExCompIdEq f)).hom
        (opExComp2 η (opExEqIso (opExCompIdEq g)).inv) := by
  cases a <;> cases b <;>
    first | rfl | exact f.elim | (cases f <;> cases g <;> cases η <;> rfl)

private theorem opExWRC {a b c d : Bool} {f g : OpExHom a b} (η : OpExHom2 f g)
    (h : OpExHom b c) (i : OpExHom c d) :
    opExWR η (opExComp h i) =
      opExComp2 (opExEqIso (opExCompEq f h i)).inv
        (opExComp2 (opExWR (opExWR η h) i) (opExEqIso (opExCompEq g h i)).hom) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | exact f.elim | exact h.elim | exact i.elim |
      (cases f <;> cases g <;> cases h <;> cases i <;>
        first | rfl | exact η.elim)

private theorem opExWA {a b c d : Bool} (f : OpExHom a b) {g g' : OpExHom b c}
    (η : OpExHom2 g g') (h : OpExHom c d) :
    opExWR (opExWL f η) h =
      opExComp2 (opExEqIso (opExCompEq f g h)).hom
        (opExComp2 (opExWL f (opExWR η h)) (opExEqIso (opExCompEq f g' h)).inv) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | exact f.elim | exact h.elim |
      (cases f <;> cases g <;> cases g' <;> cases h <;>
        first | rfl | exact η.elim)

private theorem opExWE {a b c : Bool} {f g : OpExHom a b} {h i : OpExHom b c}
    (η : OpExHom2 f g) (θ : OpExHom2 h i) :
    opExComp2 (opExWL f θ) (opExWR η i) = opExComp2 (opExWR η h) (opExWL g θ) := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact f.elim | exact h.elim |
      (cases f <;> cases g <;> cases h <;> cases i <;> cases η <;> cases θ <;> rfl)

private theorem opExPent {a b c d e : Bool} (f : OpExHom a b) (g : OpExHom b c)
    (h : OpExHom c d) (i : OpExHom d e) :
    opExComp2 (opExWR (opExEqIso (opExCompEq f g h)).hom i)
      (opExComp2 (opExEqIso (opExCompEq f (opExComp g h) i)).hom
        (opExWL f (opExEqIso (opExCompEq g h i)).hom)) =
    opExComp2 (opExEqIso (opExCompEq (opExComp f g) h i)).hom
      (opExEqIso (opExCompEq f g (opExComp h i))).hom := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    first | rfl | exact f.elim | exact g.elim | exact h.elim | exact i.elim |
      (cases f <;> rfl) | (cases g <;> rfl) | (cases h <;> rfl) | (cases i <;> rfl)

private theorem opExTri {a b c : Bool} (f : OpExHom a b) (g : OpExHom b c) :
    opExComp2 (opExEqIso (opExCompEq f (opExId b) g)).hom
      (opExWL f (opExEqIso (opExIdCompEq g)).hom) =
    opExWR (opExEqIso (opExCompIdEq f)).hom g := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact f.elim | exact g.elim | (cases f <;> rfl) | (cases g <;> rfl)

private theorem opExIWR' {a b c : Bool} (f : OpExHom a b) (g : OpExHom b c) :
    opExWR (opExId2 f) g = opExId2 (opExComp f g) := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact f.elim | exact g.elim

private instance opExBicat : Bicategory.{0, 0} OpEx where
  Hom := OpExHom
  id := opExId
  comp := opExComp
  homCategory := opExHomCat
  whiskerLeft := fun {_ _ _} f {_ _} η => opExWL f η
  whiskerRight := fun {_ _ _} {_ _} η h => opExWR η h
  associator := fun {_ _ _ _} f g h => opExEqIso (opExCompEq f g h)
  leftUnitor := fun {_ _} f => opExEqIso (opExIdCompEq f)
  rightUnitor := fun {_ _} f => opExEqIso (opExCompIdEq f)
  whiskerLeft_id := fun {_ _ _} f g => opExWLI f g
  whiskerLeft_comp := fun {_ _ _} f {_ _ _} η θ => opExWLC f η θ
  id_whiskerLeft := fun {_ _} {_ _} η => opExIWL η
  comp_whiskerLeft := fun {_ _ _ _} f g {_ _} η => opExCWL f g η
  id_whiskerRight := fun {_ _ _} f g => opExIWR' f g
  comp_whiskerRight := fun {_ _ _} {_ _ _} η θ h => opExCWR η θ h
  whiskerRight_id := fun {_ _} {_ _} η => opExWRI η
  whiskerRight_comp := fun {_ _ _ _} {_ _} η g h => opExWRC η g h
  whisker_assoc := fun {_ _ _ _} f {_ _} η h => opExWA f η h
  whisker_exchange := fun {_ _ _} {_ _ _ _} η θ => opExWE η θ
  pentagon := fun {_ _ _ _ _} f g h i => opExPent f g h i
  triangle := fun {_ _ _} f g => opExTri f g

/-- Part 1: `(X, 𝟙 X)` is not biterminal in `LaxSlice OpEx X`. -/
private theorem part1 :
    ∃ (C : Type) (_ : Bicategory.{0, 0} C) (X : C),
      ¬ IsBiterminal (⟨X, 𝟙 X⟩ : LaxSlice C X) := by
  refine ⟨OpEx, opExBicat, (true : Bool), fun hbt => ?_⟩
  let u : LaxSlice OpEx (true : Bool) := ⟨(false : Bool), (false : Bool)⟩
  let t : LaxSlice OpEx (true : Bool) := ⟨(true : Bool), PUnit.unit⟩
  obtain ⟨e⟩ := hbt u
  let m₁ : u ⟶ t := ⟨(true : Bool), (false : Bool)⟩
  let m₂ : u ⟶ t := ⟨(true : Bool), (true : Bool)⟩
  have hiso : m₁ ≅ m₂ :=
    e.unitIso.app m₁ ≪≫ e.inverse.mapIso (Discrete.eqToIso (Subsingleton.elim _ _)) ≪≫
      (e.unitIso.app m₂).symm
  have hv : hiso.hom.val = PUnit.unit := Subsingleton.elim (α := PUnit) _ _
  have hp := hiso.hom.property
  rw [hv] at hp
  have hfalse : (false : Bool) = true := hp
  exact Bool.false_ne_true hfalse

/-! ## Parts 2 & 3: Inc-lax terminality failure and intrinsic impossibility -/

/-- The terminal locally discrete bicategory `C1`. -/
private abbrev C1 : Type := LocallyDiscrete PUnit.{1}

/-- The walking-arrow locally discrete bicategory `B2`. -/
private abbrev B2 : Type := LocallyDiscrete (Fin 2)

/-- The constant pseudopresheaf `C1ᵒᵖ ⥤ᵖ Cat` with value `Fin 2`. -/
private def constFin2 : C1ᵒᵖ ⥤ᵖ Cat.{0, 0} where
  obj _ := Cat.of (Fin 2)
  map _ := (𝟭 (Fin 2)).toCatHom
  map₂ _ := 𝟙 ((𝟭 (Fin 2)).toCatHom)
  map₂_id _ := rfl
  map₂_comp _ _ := (Category.id_comp _).symm
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _

private theorem constFin2_not_birep : ¬ IsBirepresentable constFin2 := by
  rintro ⟨X, η, heq⟩
  let A : C1ᵒᵖ := op ⟨PUnit.unit⟩
  let F : (A.unop ⟶ X) ⥤ Fin 2 := (η.app A).toFunctor
  have : F.IsEquivalence := heq A
  let e : (A.unop ⟶ X) ≌ Fin 2 := F.asEquivalence
  have hX : X = ⟨PUnit.unit⟩ := by cases X; rfl
  have hsub : Subsingleton (A.unop ⟶ X) := by
    subst hX
    exact ⟨fun f g => Discrete.ext (Subsingleton.elim f.as g.as)⟩
  let i01 : (0 : Fin 2) ≅ (1 : Fin 2) :=
    (e.counitIso.app 0).symm ≪≫
      e.functor.mapIso (eqToIso (hsub.elim (e.inverse.obj 0) (e.inverse.obj 1))) ≪≫
      e.counitIso.app 1
  have hle : (1 : Fin 2) ≤ 0 := leOfHom i01.inv
  exact absurd hle (by decide)

private theorem part2 :
    ∃ (C : Type) (_ : Bicategory.{0, 0} C) (F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}) (e : El F),
      IsIncLaxTerminal e ∧ ¬ IsBirepresentable F := by
  refine ⟨C1, inferInstance, constFin2, ⟨⟨PUnit.unit⟩, (1 : Fin 2)⟩, ?_, constFin2_not_birep⟩
  let t : El constFin2 := ⟨⟨PUnit.unit⟩, (1 : Fin 2)⟩
  have hsubFin2 : ∀ (x y : Fin 2) (p q : x ⟶ y), p = q := fun _ _ p q => Subsingleton.elim p q
  let κ : Lax.LaxTrans (Pseudofunctor.id (El constFin2)).toLax
      (constPseudo (El constFin2) t).toLax :=
    { app := fun a => ⟨𝟙 a.base, @homOfLE (Fin 2) _ a.fiber 1 (Fin.le_last a.fiber)⟩
      naturality := fun {_ _} _ => ⟨𝟙 _, hsubFin2 _ _ _ _⟩
      naturality_naturality := fun _ => Subtype.ext (Subsingleton.elim _ _)
      naturality_id := fun _ => Subtype.ext (Subsingleton.elim _ _)
      naturality_comp := fun _ _ => Subtype.ext (Subsingleton.elim _ _) }
  refine ⟨κ, fun a => ⟨Limits.IsInitial.ofUniqueHom
    (fun g => ⟨⟨⟨rfl⟩⟩, hsubFin2 _ _ _ _⟩)
    (fun _ _ => Subtype.ext (Subsingleton.elim _ _))⟩⟩

private theorem part3 :
    ¬ ∃ P : ∀ (E : Type) [Bicategory.{0, 0} E], E → Prop,
      IsStrictIsoInvariant P ∧
      (∀ (C : Type) [Bicategory.{0, 0} C] (X : C), P (LaxSlice C X) ⟨X, 𝟙 X⟩) ∧
      (∀ (C : Type) [Bicategory.{0, 0} C] (F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}),
        (∃ e : El F, P (El F) e) → IsBirepresentable F) := by
  rintro ⟨P, hinv, h1, h2⟩
  let x1 : B2 := ⟨(1 : Fin 2)⟩
  let to1 : LaxSlice B2 x1 → B2 := fun a => a.base
  let inv1 : B2 → LaxSlice B2 x1 := fun i => ⟨i, Discrete.mk (homOfLE (Fin.le_last i.as))⟩
  have hsubB2 : ∀ (a b : B2), Subsingleton (a ⟶ b) := fun a b =>
    ⟨fun f g => Discrete.ext (Subsingleton.elim f.as g.as)⟩
  have hsubB2F : ∀ (a : B2) (f g : (yoneda₀ x1).obj (op a)), f = g :=
    fun a f g => (hsubB2 a x1).elim f g
  have hsubB2F2 : ∀ (a : B2) (f g : (yoneda₀ x1).obj (op a)) (α β : f ⟶ g), α = β :=
    fun _ _ _ α β => Subsingleton.elim (h := LocallyDiscrete.subsingleton2Hom _ _) α β
  have hsubFin2 : ∀ (x y : Fin 2) (p q : x ⟶ y), p = q := fun _ _ p q => Subsingleton.elim p q
  let e1 : StrictBicatIso (LaxSlice B2 x1) B2 :=
    { toObj :=
        { toFun := to1
          invFun := inv1
          left_inv := fun a => by
            cases a with
            | mk base fiber =>
              dsimp [to1, inv1]
              congr 1
          right_inv := fun _ => rfl }
      mapHom :=
        { obj := fun f => f.hom
          map := fun α => α.val }
      invHom := fun {a b} =>
        { obj := fun h => ⟨h, Discrete.eqToHom (congrArg Discrete.as (hsubB2F a.base _ _))⟩
          map := fun β => ⟨β, hsubB2F2 a.base _ _ _ _⟩ }
      homLeftInv := by
        intro a b
        refine CategoryTheory.Functor.ext (fun f => ?_)
          (fun _ _ _ => Subtype.ext (Subsingleton.elim _ _))
        rcases f with ⟨hom, cell⟩
        dsimp
        congr 1
      homRightInv := by
        intro a b
        exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
      mapId := fun _ => rfl
      mapComp := fun _ _ => rfl
      mapWhiskerLeft := fun {_ _ _} _ {_ _} _ => Subsingleton.elim _ _
      mapWhiskerRight := fun {_ _ _} {_ _} _ _ => Subsingleton.elim _ _
      mapAssoc := fun _ _ _ => Subsingleton.elim _ _
      mapLeftUnitor := fun _ => Subsingleton.elim _ _
      mapRightUnitor := fun _ => Subsingleton.elim _ _ }
  let e2 : StrictBicatIso B2 (El constFin2) :=
    { toObj :=
        { toFun := fun i => ⟨⟨PUnit.unit⟩, i.as⟩
          invFun := fun a => ⟨a.fiber⟩
          left_inv := fun _ => rfl
          right_inv := fun a => by cases a; congr }
      mapHom := fun {a b} =>
        { obj := fun h => ElHom.mk (𝟙 (⟨PUnit.unit⟩ : C1))
            (@homOfLE (Fin 2) _ a.as b.as (leOfHom h.as))
          map := fun _ => ⟨𝟙 _, hsubFin2 _ _ _ _⟩ }
      invHom := fun {a b} =>
        { obj := fun f => Discrete.mk (@homOfLE (Fin 2) _ a.as b.as
            (@leOfHom (Fin 2) _ a.as b.as f.cell))
          map := fun _ => 𝟙 _ }
      homLeftInv := by
        intro a b
        exact CategoryTheory.Functor.ext (fun _ => (hsubB2 a b).elim _ _)
          (fun _ _ _ => Subsingleton.elim _ _)
      homRightInv := by
        intro a b
        refine CategoryTheory.Functor.ext (fun f => ?_)
          (fun _ _ _ => Subtype.ext (Subsingleton.elim _ _))
        rcases f with ⟨hom, cell⟩
        dsimp
        congr 1
      mapId := fun _ => rfl
      mapComp := fun _ _ => rfl
      mapWhiskerLeft := fun {_ _ _} _ {_ _} _ => Subtype.ext (Subsingleton.elim _ _)
      mapWhiskerRight := fun {_ _ _} {_ _} _ _ => Subtype.ext (Subsingleton.elim _ _)
      mapAssoc := fun _ _ _ => Subtype.ext (Subsingleton.elim _ _)
      mapLeftUnitor := fun _ => Subtype.ext (Subsingleton.elim _ _)
      mapRightUnitor := fun _ => Subtype.ext (Subsingleton.elim _ _) }
  have hp1 : P (LaxSlice B2 x1) ⟨x1, 𝟙 x1⟩ := h1 B2 x1
  have hp2 : P B2 x1 := hinv e1 ⟨x1, 𝟙 x1⟩ hp1
  have hp3 : P (El constFin2) ⟨⟨PUnit.unit⟩, (1 : Fin 2)⟩ := hinv e2 x1 hp2
  exact constFin2_not_birep (h2 C1 constFin2 ⟨⟨⟨PUnit.unit⟩, (1 : Fin 2)⟩, hp3⟩)

/-! ## Parts 4 & 5: Cartesian-initial characterization -/

/-- A 1-morphism in `El F` is `El.proj F`-cartesian iff its fiber cell is an isomorphism. -/
private theorem el_isCartesian_iff {C : Type} [Bicategory.{0, 0} C] (F : Cᵒᵖ ⥤ᵖ Cat.{0, 0})
    {a b : El F} (k : a ⟶ b) : IsCartesian (El.proj F) k ↔ IsIso k.cell := by
  constructor
  · intro hk
    let z : El F := ⟨a.base, (F.map k.hom.op).toFunctor.obj b.fiber⟩
    let g : z ⟶ b := ⟨k.hom, 𝟙 _⟩
    obtain ⟨u, η, γ, hcompat⟩ := (hk z).1 g (𝟙 a.base) (λ_ k.hom).symm
    let η0 : u.hom ⟶ 𝟙 a.base := η.hom
    let γ0 : u.hom ≫ k.hom ⟶ k.hom := γ.hom.val
    have hγ : γ0 = (η0 ▷ k.hom) ≫ (λ_ k.hom).hom := by
      have h1 : γ0 ≫ (λ_ k.hom).inv = η0 ▷ k.hom := by
        have hc : γ0 ≫ (λ_ k.hom).inv = 𝟙 (u.hom ≫ k.hom) ≫ η0 ▷ k.hom := hcompat
        exact hc.trans (Category.id_comp _)
      rw [← h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    let δ : (F.map k.hom.op).toFunctor.obj b.fiber ⟶ a.fiber :=
      u.cell ≫ (F.map₂ (op2 η0)).toNatTrans.app a.fiber ≫
        (F.mapId (op a.base)).hom.toNatTrans.app a.fiber
    have hδk : δ ≫ k.cell = 𝟙 _ := by
      have hp : (elComp u k).cell ≫ (F.map₂ (op2 γ0)).toNatTrans.app b.fiber = 𝟙 _ := γ.hom.property
      rw [hγ, op2_comp, F.map₂_comp] at hp
      dsimp [elComp] at hp
      rw [← Category.assoc] at hp
      rw [F.map₂_whisker_left, F.map₂_right_unitor] at hp
      dsimp at hp
      have hmc : (F.mapComp k.hom.op u.hom.op).inv.toNatTrans.app b.fiber ≫
          (F.mapComp k.hom.op u.hom.op).hom.toNatTrans.app b.fiber = 𝟙 _ :=
        congrArg (fun n => n.toNatTrans.app b.fiber) (F.mapComp k.hom.op u.hom.op).inv_hom_id
      have hmc2 : (F.mapComp k.hom.op (𝟙 (op a.base))).inv.toNatTrans.app b.fiber ≫
          (F.mapComp k.hom.op (𝟙 (op a.base))).hom.toNatTrans.app b.fiber = 𝟙 _ :=
        congrArg (fun n => n.toNatTrans.app b.fiber) (F.mapComp k.hom.op (𝟙 (op a.base))).inv_hom_id
      have hnat : (F.map u.hom.op).toFunctor.map k.cell ≫
          (F.map₂ (op2 η0)).toNatTrans.app ((F.map k.hom.op).toFunctor.obj b.fiber) =
        (F.map₂ (op2 η0)).toNatTrans.app a.fiber ≫ (F.map (𝟙 a.base).op).toFunctor.map k.cell :=
        (F.map₂ (op2 η0)).toNatTrans.naturality k.cell
      have hnat2 : (F.map (𝟙 a.base).op).toFunctor.map k.cell ≫
          (F.mapId (op a.base)).hom.toNatTrans.app ((F.map k.hom.op).toFunctor.obj b.fiber) =
        (F.mapId (op a.base)).hom.toNatTrans.app a.fiber ≫ k.cell :=
        (F.mapId (op a.base)).hom.toNatTrans.naturality k.cell
      dsimp only [z] at hp
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc] at hp
      simp only [Category.comp_id, ← Category.assoc] at hp
      dsimp only [δ]
      calc (u.cell ≫ (F.map₂ (op2 η0)).toNatTrans.app a.fiber ≫
              (F.mapId (op a.base)).hom.toNatTrans.app a.fiber) ≫ k.cell
          = u.cell ≫ (F.map₂ (op2 η0)).toNatTrans.app a.fiber ≫
              (F.mapId (op a.base)).hom.toNatTrans.app a.fiber ≫ k.cell := by
            simp [Category.assoc]
        _ = u.cell ≫ (F.map₂ (op2 η0)).toNatTrans.app a.fiber ≫
              (F.map (𝟙 a.base).op).toFunctor.map k.cell ≫
              (F.mapId (op a.base)).hom.toNatTrans.app
                ((F.map k.hom.op).toFunctor.obj b.fiber) := by
            rw [hnat2]
        _ = u.cell ≫ (F.map u.hom.op).toFunctor.map k.cell ≫
              (F.map₂ (op2 η0)).toNatTrans.app ((F.map k.hom.op).toFunctor.obj b.fiber) ≫
              (F.mapId (op a.base)).hom.toNatTrans.app
                ((F.map k.hom.op).toFunctor.obj b.fiber) := by
            rw [← Category.assoc ((F.map₂ (op2 η0)).toNatTrans.app a.fiber), ← hnat,
              Category.assoc]
        _ = 𝟙 _ := by
            simpa [Category.assoc, hmc, hmc2] using hp
    let u₁ : a ⟶ a := ⟨𝟙 a.base, k.cell ≫ δ ≫ (F.mapId (op a.base)).inv.toNatTrans.app a.fiber⟩
    let u₂ : a ⟶ a := elId a
    let id1 : 𝟙 a.base ⟶ 𝟙 a.base := 𝟙 (𝟙 a.base)
    have hδ2_eq : (elComp u₁ k).cell ≫
        (F.map₂ (op2 (id1 ▷ k.hom))).toNatTrans.app b.fiber = (elComp u₂ k).cell := by
      rw [Bicategory.id_whiskerRight, op2_id, F.map₂_id]
      have hnat_inv : (F.mapId (op a.base)).inv.toNatTrans.app a.fiber ≫
          (F.map (𝟙 (op a.base))).toFunctor.map k.cell =
        k.cell ≫ (F.mapId (op a.base)).inv.toNatTrans.app
          ((F.map k.hom.op).toFunctor.obj b.fiber) :=
        ((F.mapId (op a.base)).inv.toNatTrans.naturality k.cell).symm
      change ((k.cell ≫ δ ≫ (F.mapId (op a.base)).inv.toNatTrans.app a.fiber) ≫
            (F.map (𝟙 (op a.base))).toFunctor.map k.cell ≫
            (F.mapComp k.hom.op (𝟙 (op a.base))).inv.toNatTrans.app b.fiber) ≫
            𝟙 ((F.map (k.hom.op ≫ 𝟙 (op a.base))).toFunctor.obj b.fiber) =
          (F.mapId (op a.base)).inv.toNatTrans.app a.fiber ≫
            (F.map (𝟙 (op a.base))).toFunctor.map k.cell ≫
            (F.mapComp k.hom.op (𝟙 (op a.base))).inv.toNatTrans.app b.fiber
      calc ((k.cell ≫ δ ≫ (F.mapId (op a.base)).inv.toNatTrans.app a.fiber) ≫
              (F.map (𝟙 (op a.base))).toFunctor.map k.cell ≫
              (F.mapComp k.hom.op (𝟙 (op a.base))).inv.toNatTrans.app b.fiber) ≫
              𝟙 ((F.map (k.hom.op ≫ 𝟙 (op a.base))).toFunctor.obj b.fiber)
          = (k.cell ≫ δ ≫ (F.mapId (op a.base)).inv.toNatTrans.app a.fiber) ≫
              (F.map (𝟙 (op a.base))).toFunctor.map k.cell ≫
              (F.mapComp k.hom.op (𝟙 (op a.base))).inv.toNatTrans.app b.fiber := by
            rw [Category.comp_id]
        _ = k.cell ≫ δ ≫
              ((F.mapId (op a.base)).inv.toNatTrans.app a.fiber ≫
                (F.map (𝟙 (op a.base))).toFunctor.map k.cell) ≫
              (F.mapComp k.hom.op (𝟙 (op a.base))).inv.toNatTrans.app b.fiber := by
            simp only [Category.assoc]
        _ = k.cell ≫ (δ ≫ k.cell) ≫
              (F.mapId (op a.base)).inv.toNatTrans.app ((F.map k.hom.op).toFunctor.obj b.fiber) ≫
              (F.mapComp k.hom.op (𝟙 (op a.base))).inv.toNatTrans.app b.fiber := by
            rw [hnat_inv]; simp only [Category.assoc]
        _ = k.cell ≫
              (F.mapId (op a.base)).inv.toNatTrans.app ((F.map k.hom.op).toFunctor.obj b.fiber) ≫
              (F.mapComp k.hom.op (𝟙 (op a.base))).inv.toNatTrans.app b.fiber := by
            rw [hδk, Category.id_comp]
        _ = (F.mapId (op a.base)).inv.toNatTrans.app a.fiber ≫
              (F.map (𝟙 (op a.base))).toFunctor.map k.cell ≫
              (F.mapComp k.hom.op (𝟙 (op a.base))).inv.toNatTrans.app b.fiber := by
            rw [← Category.assoc, ← hnat_inv, Category.assoc]
    obtain ⟨θ, ⟨hθval, _⟩, _⟩ := (hk a).2 u₁ u₂ id1 ⟨id1 ▷ k.hom, hδ2_eq⟩
      (by
        change id1 ▷ k.hom = 𝟙 (u₁.hom ≫ k.hom) ≫ id1 ▷ k.hom ≫ 𝟙 (u₂.hom ≫ k.hom)
        rw [Category.id_comp]
        exact (Category.comp_id (id1 ▷ k.hom)).symm)
    have hθp : u₁.cell = u₂.cell := by
      have hp : u₁.cell ≫ (F.map₂ (op2 (θ.val : u₁.hom ⟶ u₂.hom))).toNatTrans.app a.fiber =
          u₂.cell := θ.property
      have htv : (θ.val : u₁.hom ⟶ u₂.hom) = 𝟙 (𝟙 a.base) := hθval
      rw [htv] at hp
      change u₁.cell ≫ (F.map₂ (𝟙 (𝟙 (op a.base)))).toNatTrans.app a.fiber = u₂.cell at hp
      rw [F.map₂_id] at hp
      exact (Category.comp_id u₁.cell).symm.trans hp
    have hkδ : k.cell ≫ δ = 𝟙 a.fiber := by
      have hmi : (F.mapId (op a.base)).inv.toNatTrans.app a.fiber ≫
          (F.mapId (op a.base)).hom.toNatTrans.app a.fiber = 𝟙 _ :=
        congrArg (fun n => n.toNatTrans.app a.fiber) (F.mapId (op a.base)).inv_hom_id
      have hu2 : u₂.cell = (F.mapId (op a.base)).inv.toNatTrans.app a.fiber := rfl
      have h := congrArg (· ≫ (F.mapId (op a.base)).hom.toNatTrans.app a.fiber) hθp
      rw [hu2] at h
      dsimp [u₁] at h
      simpa [Category.assoc, hmi] using h
    exact ⟨⟨δ, hkδ, hδk⟩⟩
  · intro hiso z
    constructor
    · intro g h β
      let h0 : z.base ⟶ a.base := h
      let β0 : g.hom ≅ h0 ≫ k.hom := β
      let ucell : z.fiber ⟶ (F.map h0.op).toFunctor.obj a.fiber :=
        g.cell ≫ (F.map₂ (op2 β0.hom)).toNatTrans.app b.fiber ≫
          (F.mapComp k.hom.op h0.op).hom.toNatTrans.app b.fiber ≫
          (F.map h0.op).toFunctor.map (@inv _ _ _ _ k.cell hiso)
      let u : z ⟶ a := ⟨h0, ucell⟩
      have hγeq : (elComp u k).cell ≫ (F.map₂ (op2 β0.inv)).toNatTrans.app b.fiber = g.cell := by
        dsimp [u, elComp, ucell]
        have hmc : (F.mapComp k.hom.op h0.op).hom.toNatTrans.app b.fiber ≫
            (F.mapComp k.hom.op h0.op).inv.toNatTrans.app b.fiber = 𝟙 _ :=
          congrArg (fun n => n.toNatTrans.app b.fiber) (F.mapComp k.hom.op h0.op).hom_inv_id
        simp only [Category.assoc]
        rw [← Category.assoc ((F.map h0.op).toFunctor.map (@inv _ _ _ _ k.cell hiso)),
          ← (F.map h0.op).toFunctor.map_comp,
          @IsIso.inv_hom_id _ _ _ _ k.cell hiso, (F.map h0.op).toFunctor.map_id,
          Category.id_comp,
          ← Category.assoc ((F.mapComp k.hom.op h0.op).hom.toNatTrans.app b.fiber),
          hmc, Category.id_comp]
        have hbi : (F.map₂ (op2 β0.hom)).toNatTrans.app b.fiber ≫
            (F.map₂ (op2 β0.inv)).toNatTrans.app b.fiber = 𝟙 _ := by
          exact congrArg (fun n => n.toNatTrans.app b.fiber)
            ((F.map₂_comp (op2 β0.hom) (op2 β0.inv)).symm.trans
              (by rw [← op2_comp, Iso.hom_inv_id, op2_id, F.map₂_id]))
        rw [hbi, Category.comp_id]
      let γ : u ≫ k ≅ g :=
        { hom := ⟨β0.inv, hγeq⟩
          inv := ⟨β0.hom, by
            have hbi : (F.map₂ (op2 β0.inv)).toNatTrans.app b.fiber ≫
                (F.map₂ (op2 β0.hom)).toNatTrans.app b.fiber = 𝟙 _ :=
              congrArg (fun n => n.toNatTrans.app b.fiber)
                ((F.map₂_comp (op2 β0.inv) (op2 β0.hom)).symm.trans
                  (by rw [← op2_comp, Iso.inv_hom_id, op2_id, F.map₂_id]))
            exact (congrArg (· ≫ (F.map₂ (op2 β0.hom)).toNatTrans.app b.fiber) hγeq.symm).trans
              ((Category.assoc _ _ _).trans
                ((congrArg ((elComp u k).cell ≫ ·) hbi).trans (Category.comp_id _)))⟩
          hom_inv_id := Subtype.ext (Iso.inv_hom_id β0)
          inv_hom_id := Subtype.ext (Iso.hom_inv_id β0) }
      refine ⟨u, Iso.refl h0, γ, ?_⟩
      change β0.inv ≫ β0.hom = 𝟙 (h0 ≫ k.hom) ≫ 𝟙 h0 ▷ k.hom
      rw [Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.id_comp]
    · intro u₁ u₂ θC δ hδ
      let θ0 : u₁.hom ⟶ u₂.hom := θC
      let δ0 : u₁.hom ≫ k.hom ⟶ u₂.hom ≫ k.hom := δ.val
      have hδv : δ0 = θ0 ▷ k.hom := by
        have hd : δ0 = 𝟙 (u₁.hom ≫ k.hom) ≫ θ0 ▷ k.hom ≫ 𝟙 (u₂.hom ≫ k.hom) := hδ
        rw [Category.id_comp, Category.comp_id] at hd
        exact hd
      have hcell : u₁.cell ≫ (F.map₂ (op2 θ0)).toNatTrans.app a.fiber = u₂.cell := by
        have hp : (elComp u₁ k).cell ≫ (F.map₂ (op2 δ0)).toNatTrans.app b.fiber =
            (elComp u₂ k).cell := δ.property
        dsimp [elComp] at hp
        rw [hδv, op2_whiskerRight, F.map₂_whisker_left] at hp
        dsimp [elComp] at hp
        have hmc : (F.mapComp k.hom.op u₁.hom.op).inv.toNatTrans.app b.fiber ≫
            (F.mapComp k.hom.op u₁.hom.op).hom.toNatTrans.app b.fiber = 𝟙 _ :=
          congrArg (fun n => n.toNatTrans.app b.fiber) (F.mapComp k.hom.op u₁.hom.op).inv_hom_id
        simp only [Category.assoc] at hp
        rw [← Category.assoc ((F.mapComp k.hom.op u₁.hom.op).inv.toNatTrans.app b.fiber),
          hmc, Category.id_comp] at hp
        have hnat : (F.map u₁.hom.op).toFunctor.map k.cell ≫
            (F.map₂ (op2 θ0)).toNatTrans.app ((F.map k.hom.op).toFunctor.obj b.fiber) =
          (F.map₂ (op2 θ0)).toNatTrans.app a.fiber ≫ (F.map u₂.hom.op).toFunctor.map k.cell :=
          (F.map₂ (op2 θ0)).toNatTrans.naturality k.cell
        rw [← Category.assoc ((F.map u₁.hom.op).toFunctor.map k.cell), hnat] at hp
        have hcancel : u₁.cell ≫ (F.map₂ (op2 θ0)).toNatTrans.app a.fiber ≫
            (F.map u₂.hom.op).toFunctor.map k.cell =
          u₂.cell ≫ (F.map u₂.hom.op).toFunctor.map k.cell :=
          (cancel_mono ((F.mapComp k.hom.op u₂.hom.op).inv.toNatTrans.app b.fiber)).mp (by
            simpa only [← Category.assoc] using hp)
        have hcancel2 := (cancel_mono ((F.map u₂.hom.op).toFunctor.map k.cell)).mp (by
          simpa only [← Category.assoc] using hcancel)
        exact hcancel2
      refine ⟨⟨θC, hcell⟩, ⟨rfl, Subtype.ext hδv.symm⟩, fun θ' ⟨hθ', _⟩ => Subtype.ext hθ'⟩

/-- The Yoneda functor `(a ⟶ X) ⥤ F(a)` induced by an element `u : F(X)`. -/
private def yonedaApp {C : Type} [Bicategory.{0, 0} C] (F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}) (X : C)
    (u : F.obj (op X)) (a : C) : (a ⟶ X) ⥤ F.obj (op a) where
  obj h := (F.map h.op).toFunctor.obj u
  map θ := (F.map₂ (op2 θ)).toNatTrans.app u
  map_id h := congrArg (fun n => n.toNatTrans.app u) (F.map₂_id h.op)
  map_comp θ η := congrArg (fun n => n.toNatTrans.app u) (F.map₂_comp (op2 θ) (op2 η))

/-- The strong natural transformation `yoneda₀ X ⟶ F` associated to `u : F(X)`. -/
private def yonedaTrans {C : Type} [Bicategory.{0, 0} C] (F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}) (X : C)
    (u : F.obj (op X)) : StrongTrans (yoneda₀ X) F where
  app A := (yonedaApp F X u A.unop).toCatHom
  naturality {A B} f :=
    Cat.Hom.isoMk <| NatIso.ofComponents
      (fun h => (Cat.Hom.toNatIso (F.mapComp h.op f)).app u)
      (fun {h₁ h₂} θ => by
        dsimp [yonedaApp, yoneda₀, precomposingCat]
        have hwr := congrArg (fun n => n.toNatTrans.app u) (F.map₂_whisker_right (op2 θ) f)
        have hmc := congrArg (fun n => n.toNatTrans.app u) (F.mapComp h₂.op f).inv_hom_id
        dsimp at hwr hmc
        calc (F.map₂ (op2 θ ▷ f)).toNatTrans.app u ≫ (F.mapComp h₂.op f).hom.toNatTrans.app u
            = ((F.mapComp h₁.op f).hom.toNatTrans.app u ≫
                (F.map f).toFunctor.map ((F.map₂ (op2 θ)).toNatTrans.app u) ≫
                (F.mapComp h₂.op f).inv.toNatTrans.app u) ≫
              (F.mapComp h₂.op f).hom.toNatTrans.app u := by rw [hwr]
          _ = (F.mapComp h₁.op f).hom.toNatTrans.app u ≫
                (F.map f).toFunctor.map ((F.map₂ (op2 θ)).toNatTrans.app u) := by
              rw [Category.assoc, Category.assoc, hmc, Category.comp_id])
  naturality_naturality {A B} {f g} η := by
    ext h
    dsimp [yonedaApp, yoneda₀, precomposingCat]
    have hwl := congrArg (fun n => n.toNatTrans.app u) (F.map₂_whisker_left h.op η)
    have hmc := congrArg (fun n => n.toNatTrans.app u) (F.mapComp h.op g).inv_hom_id
    dsimp at hwl hmc
    calc (F.map₂ (h.op ◁ η)).toNatTrans.app u ≫ (F.mapComp h.op g).hom.toNatTrans.app u
        = ((F.mapComp h.op f).hom.toNatTrans.app u ≫
            (F.map₂ η).toNatTrans.app ((F.map h.op).toFunctor.obj u) ≫
            (F.mapComp h.op g).inv.toNatTrans.app u) ≫
          (F.mapComp h.op g).hom.toNatTrans.app u := by rw [hwl]
      _ = (F.mapComp h.op f).hom.toNatTrans.app u ≫
            (F.map₂ η).toNatTrans.app ((F.map h.op).toFunctor.obj u) := by
          rw [Category.assoc, Category.assoc, hmc, Category.comp_id]
  naturality_id A := by
    ext h
    have hru := congrArg (fun n => n.toNatTrans.app u) (F.map₂_right_unitor h.op)
    change (F.mapComp h.op (𝟙 A)).hom.toNatTrans.app u ≫
        (F.mapId A).hom.toNatTrans.app ((F.map h.op).toFunctor.obj u) =
      (F.map₂ (ρ_ h.op).hom).toNatTrans.app u ≫ 𝟙 _ ≫ 𝟙 _
    have hru' : (F.map₂ (ρ_ h.op).hom).toNatTrans.app u =
        (F.mapComp h.op (𝟙 A)).hom.toNatTrans.app u ≫
          (F.mapId A).hom.toNatTrans.app ((F.map h.op).toFunctor.obj u) := by
      have h1 : (F.map₂ (ρ_ h.op).hom).toNatTrans.app u =
          (F.mapComp h.op (𝟙 A)).hom.toNatTrans.app u ≫
            (F.mapId A).hom.toNatTrans.app ((F.map h.op).toFunctor.obj u) ≫ 𝟙 _ := hru
      rwa [Category.comp_id] at h1
    rw [hru', Category.comp_id, Category.comp_id]
  naturality_comp {A B D} f g := by
    ext h
    let h0 : unop A ⟶ X := h
    have ha := congrArg (fun n => n.toNatTrans.app u) (F.map₂_associator h0.op f g)
    have ha' : (F.map₂ (α_ h0.op f g).hom).toNatTrans.app u =
        (F.mapComp (h0.op ≫ f) g).hom.toNatTrans.app u ≫
          (F.map g).toFunctor.map ((F.mapComp h0.op f).hom.toNatTrans.app u) ≫
          (F.mapComp f g).inv.toNatTrans.app ((F.map h0.op).toFunctor.obj u) ≫
          (F.mapComp h0.op (f ≫ g)).inv.toNatTrans.app u := by
      have h1 : (F.map₂ (α_ h0.op f g).hom).toNatTrans.app u =
          (F.mapComp (h0.op ≫ f) g).hom.toNatTrans.app u ≫
            (F.map g).toFunctor.map ((F.mapComp h0.op f).hom.toNatTrans.app u) ≫ 𝟙 _ ≫
            (F.mapComp f g).inv.toNatTrans.app ((F.map h0.op).toFunctor.obj u) ≫
            (F.mapComp h0.op (f ≫ g)).inv.toNatTrans.app u := ha
      rwa [Category.id_comp] at h1
    have hmc3 : (F.mapComp f g).inv.toNatTrans.app ((F.map h0.op).toFunctor.obj u) ≫
        (F.mapComp f g).hom.toNatTrans.app ((F.map h0.op).toFunctor.obj u) = 𝟙 _ :=
      congrArg (fun n => n.toNatTrans.app ((F.map h0.op).toFunctor.obj u))
        (F.mapComp f g).inv_hom_id
    have hmc4 : (F.mapComp h0.op (f ≫ g)).inv.toNatTrans.app u ≫
        (F.mapComp h0.op (f ≫ g)).hom.toNatTrans.app u = 𝟙 _ :=
      congrArg (fun n => n.toNatTrans.app u) (F.mapComp h0.op (f ≫ g)).inv_hom_id
    have hinv : (F.map₂ (α_ h0.op f g).inv).toNatTrans.app u ≫
        (F.map₂ (α_ h0.op f g).hom).toNatTrans.app u = 𝟙 _ :=
      congrArg (fun n => n.toNatTrans.app u)
        ((F.map₂_comp (α_ h0.op f g).inv (α_ h0.op f g).hom).symm.trans
          (by rw [Iso.inv_hom_id, F.map₂_id]))
    change (F.mapComp h0.op (f ≫ g)).hom.toNatTrans.app u ≫
        (F.mapComp f g).hom.toNatTrans.app ((F.map h0.op).toFunctor.obj u) =
      (F.map₂ (α_ h0.op f g).inv).toNatTrans.app u ≫ 𝟙 _ ≫
        (F.mapComp (h0.op ≫ f) g).hom.toNatTrans.app u ≫ 𝟙 _ ≫
        (F.map g).toFunctor.map ((F.mapComp h0.op f).hom.toNatTrans.app u) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    have htail : (F.mapComp f g).inv.toNatTrans.app ((F.map h0.op).toFunctor.obj u) ≫
        (F.mapComp h0.op (f ≫ g)).inv.toNatTrans.app u ≫
        (F.mapComp h0.op (f ≫ g)).hom.toNatTrans.app u ≫
        (F.mapComp f g).hom.toNatTrans.app ((F.map h0.op).toFunctor.obj u) = 𝟙 _ := by
      rw [← Category.assoc ((F.mapComp h0.op (f ≫ g)).inv.toNatTrans.app u),
        hmc4, Category.id_comp, hmc3]
    calc (F.mapComp h0.op (f ≫ g)).hom.toNatTrans.app u ≫
            (F.mapComp f g).hom.toNatTrans.app ((F.map h0.op).toFunctor.obj u)
        = 𝟙 _ ≫ (F.mapComp h0.op (f ≫ g)).hom.toNatTrans.app u ≫
            (F.mapComp f g).hom.toNatTrans.app ((F.map h0.op).toFunctor.obj u) :=
          (Category.id_comp _).symm
      _ = ((F.map₂ (α_ h0.op f g).inv).toNatTrans.app u ≫
            (F.map₂ (α_ h0.op f g).hom).toNatTrans.app u) ≫
            (F.mapComp h0.op (f ≫ g)).hom.toNatTrans.app u ≫
            (F.mapComp f g).hom.toNatTrans.app ((F.map h0.op).toFunctor.obj u) := by
          rw [hinv]
      _ = (F.map₂ (α_ h0.op f g).inv).toNatTrans.app u ≫
            (F.mapComp (h0.op ≫ f) g).hom.toNatTrans.app u ≫
            (F.map g).toFunctor.map ((F.mapComp h0.op f).hom.toNatTrans.app u) := by
          rw [ha']
          simp only [Category.assoc]
          rw [htail]
          exact congrArg ((F.map₂ (α_ h0.op f g).inv).toNatTrans.app u ≫ ·)
            (congrArg ((F.mapComp (h0.op ≫ f) g).hom.toNatTrans.app u ≫ ·) (Category.comp_id _))

private theorem el_isCartInitial_iff {C : Type} [Bicategory.{0, 0} C] (F : Cᵒᵖ ⥤ᵖ Cat.{0, 0})
    (X : C) (u : F.obj (op X)) :
    IsCartInitial (El.proj F) ⟨X, u⟩ ↔ ∀ A : C, (yonedaApp F X u A).IsEquivalence := by
  constructor
  · rintro ⟨hex, hall⟩ A
    have hff : ∀ (f h : A ⟶ X), Function.Bijective ((yonedaApp F X u A).map (X := f) (Y := h)) := by
      intro f h
      let a : El F := ⟨A, (F.map f.op).toFunctor.obj u⟩
      let kf : a ⟶ ⟨X, u⟩ := ⟨f, 𝟙 _⟩
      have hkfc : IsCartesian (El.proj F) kf := (el_isCartesian_iff F kf).mpr inferInstance
      obtain ⟨hinit⟩ := hall a kf hkfc
      constructor
      · intro θ₁ θ₂ heq
        let g : a ⟶ ⟨X, u⟩ := ⟨h, (yonedaApp F X u A).map θ₁⟩
        let h1 : kf ⟶ g := ⟨θ₁, Category.id_comp _⟩
        let h2 : kf ⟶ g := ⟨θ₂, (Category.id_comp _).trans heq.symm⟩
        exact congrArg Subtype.val (hinit.hom_ext h1 h2)
      · intro β
        let g : a ⟶ ⟨X, u⟩ := ⟨h, β⟩
        let θ := hinit.to g
        exact ⟨θ.val, (Category.id_comp _).symm.trans θ.property⟩
    have hess : ∀ x : F.obj (op A), ∃ h : A ⟶ X, Nonempty ((yonedaApp F X u A).obj h ≅ x) := by
      intro x
      obtain ⟨k, hkc⟩ := hex ⟨A, x⟩
      have : IsIso k.cell := (el_isCartesian_iff F k).mp hkc
      exact ⟨k.hom, ⟨(asIso k.cell).symm⟩⟩
    have hFull : (yonedaApp F X u A).Full :=
      ⟨fun {f h} β =>
        let ⟨θ, hθ⟩ := (hff f h).2 β
        ⟨θ, hθ⟩⟩
    have hFaith : (yonedaApp F X u A).Faithful :=
      ⟨fun {f h} θ₁ θ₂ heq => (hff f h).1 heq⟩
    have hEss : (yonedaApp F X u A).EssSurj :=
      ⟨fun x => let ⟨h, ⟨i⟩⟩ := hess x; ⟨h, ⟨i⟩⟩⟩
    exact { full := hFull, faithful := hFaith, essSurj := hEss }
  · intro heq
    constructor
    · intro a
      have := heq a.base
      let h := (yonedaApp F X u a.base).objPreimage a.fiber
      let i := ((yonedaApp F X u a.base).objObjPreimageIso a.fiber).symm
      let k : a ⟶ ⟨X, u⟩ := ⟨h, i.hom⟩
      exact ⟨k, (el_isCartesian_iff F k).mpr ⟨⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩⟩⟩
    · intro a k hkc
      have := heq a.base
      have hkiso : IsIso k.cell := (el_isCartesian_iff F k).mp hkc
      refine ⟨Limits.IsInitial.ofUniqueHom (fun g => ?_) (fun g θ => ?_)⟩
      · let θ₀ : k.hom ⟶ g.hom :=
          (yonedaApp F X u a.base).preimage (@inv _ _ _ _ k.cell hkiso ≫ g.cell)
        refine ⟨θ₀, ?_⟩
        have hpre : (F.map₂ (op2 θ₀)).toNatTrans.app u = @inv _ _ _ _ k.cell hkiso ≫ g.cell :=
          (yonedaApp F X u a.base).map_preimage _
        change k.cell ≫ (F.map₂ (op2 θ₀)).toNatTrans.app u = g.cell
        rw [hpre, ← Category.assoc, @IsIso.hom_inv_id _ _ _ _ k.cell hkiso, Category.id_comp]
      · apply Subtype.ext
        apply (yonedaApp F X u a.base).map_injective
        have hp : k.cell ≫ (yonedaApp F X u a.base).map θ.val = g.cell := θ.property
        have h : (yonedaApp F X u a.base).map θ.val = @inv _ _ _ _ k.cell hkiso ≫ g.cell := by
          have h1 := congrArg (@inv _ _ _ _ k.cell hkiso ≫ ·) hp
          exact ((Category.id_comp _).symm.trans
            ((congrArg (· ≫ _) (@IsIso.inv_hom_id _ _ _ _ k.cell hkiso).symm).trans
              (Category.assoc _ _ _))).trans h1
        rw [(yonedaApp F X u a.base).map_preimage _]
        exact h

private theorem part4 (C : Type) [Bicategory.{0, 0} C] (X : C) :
    IsCartInitial (LaxSlice.proj C X) ⟨X, 𝟙 X⟩ := by
  let u : (yoneda₀ X).obj (op X) := (𝟙 X : X ⟶ X)
  change IsCartInitial (El.proj (yoneda₀ X)) ⟨X, u⟩
  rw [el_isCartInitial_iff (yoneda₀ X) X u]
  intro A
  let eIso : yonedaApp (yoneda₀ X) X u A ≅ 𝟭 (A ⟶ X) :=
    NatIso.ofComponents (fun h => ρ_ h) (fun θ => Bicategory.rightUnitor_naturality θ)
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ eIso.symm Functor.isEquivalence_refl

private theorem part5 (C : Type) [Bicategory.{0, 0} C] (F : Cᵒᵖ ⥤ᵖ Cat.{0, 0}) :
    IsBirepresentable F ↔ ∃ e : El F, IsCartInitial (El.proj F) e := by
  constructor
  · rintro ⟨X, η, heq⟩
    let ηA : (A : C) → (A ⟶ X) ⥤ F.obj (op A) := fun A => (η.app (op A)).toFunctor
    let u : F.obj (op X) := (η.app (op X)).toFunctor.obj (𝟙 X)
    refine ⟨⟨X, u⟩, (el_isCartInitial_iff F X u).mpr fun A => ?_⟩
    have : (ηA A).IsEquivalence := heq (op A)
    let eIso : yonedaApp F X u A ≅ ηA A :=
      NatIso.ofComponents
        (fun h => (Cat.Hom.toNatIso (η.naturality h.op)).symm.app (𝟙 X) ≪≫
          (ηA A).mapIso (ρ_ h))
        (fun {h₁ h₂} θ => by
          dsimp [yonedaApp, Iso.symm_hom]
          have hn := congrArg (fun n => n.toNatTrans.app (𝟙 X))
            (η.naturality_naturality (op2 θ))
          have h1 : (F.map₂ (op2 θ)).toNatTrans.app u ≫
              (η.naturality h₂.op).inv.toNatTrans.app (𝟙 X) =
              (η.naturality h₁.op).inv.toNatTrans.app (𝟙 X) ≫
              (ηA A).map (θ ▷ 𝟙 X) := by
            have hni : (η.naturality h₁.op).inv.toNatTrans.app (𝟙 X) ≫
                ((η.naturality h₁.op).hom.toNatTrans.app (𝟙 X) ≫
                  (F.map₂ (op2 θ)).toNatTrans.app u) ≫
                (η.naturality h₂.op).inv.toNatTrans.app (𝟙 X) =
              (η.naturality h₁.op).inv.toNatTrans.app (𝟙 X) ≫
                ((ηA A).map (θ ▷ 𝟙 X) ≫
                  (η.naturality h₂.op).hom.toNatTrans.app (𝟙 X)) ≫
                (η.naturality h₂.op).inv.toNatTrans.app (𝟙 X) :=
              congrArg (fun t =>
                (η.naturality h₁.op).inv.toNatTrans.app (𝟙 X) ≫ t ≫
                  (η.naturality h₂.op).inv.toNatTrans.app (𝟙 X)) hn.symm
            have hi1 : (η.naturality h₁.op).inv.toNatTrans.app (𝟙 X) ≫
                (η.naturality h₁.op).hom.toNatTrans.app (𝟙 X) = 𝟙 _ :=
              congrArg (fun n => n.toNatTrans.app (𝟙 X)) (η.naturality h₁.op).inv_hom_id
            have hi2 : (η.naturality h₂.op).hom.toNatTrans.app (𝟙 X) ≫
                (η.naturality h₂.op).inv.toNatTrans.app (𝟙 X) = 𝟙 _ :=
              congrArg (fun n => n.toNatTrans.app (𝟙 X)) (η.naturality h₂.op).hom_inv_id
            simp only [Category.assoc] at hni
            rw [← Category.assoc ((η.naturality h₁.op).inv.toNatTrans.app (𝟙 X)), hi1,
              Category.id_comp] at hni
            exact hni.trans
              (congrArg ((η.naturality h₁.op).inv.toNatTrans.app (𝟙 X) ≫ ·)
                ((Category.assoc _ _ _).trans
                  ((congrArg ((ηA A).map (θ ▷ 𝟙 X) ≫ ·) hi2).trans (Category.comp_id _))))
          have hs (h : A ⟶ X) :
              ((Cat.Hom.toNatIso (η.naturality h.op)).symm.app (𝟙 X)).hom =
                (η.naturality h.op).inv.toNatTrans.app (𝟙 X) := rfl
          rw [hs h₁, hs h₂, ← Category.assoc, h1]
          exact (Category.assoc _ _ _).trans
            ((congrArg ((η.naturality h₁.op).inv.toNatTrans.app (𝟙 X) ≫ ·)
              (Eq.trans ((ηA A).map_comp (θ ▷ 𝟙 X) (ρ_ h₂).hom).symm
                (Eq.trans (congrArg (ηA A).map (Bicategory.rightUnitor_naturality θ))
                  ((ηA A).map_comp (ρ_ h₁).hom θ)))).trans (Category.assoc _ _ _).symm))
    exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ eIso.symm (heq (op A))
  · rintro ⟨⟨X, u⟩, hci⟩
    have heq := (el_isCartInitial_iff F X u).mp hci
    exact ⟨X, yonedaTrans F X u, fun A => heq A.unop⟩

end MO383941Proof

theorem OMA.solution : type_of% @OMA.S_mo_383941.main :=
  ⟨MO383941Proof.part1, MO383941Proof.part2, MO383941Proof.part3,
    MO383941Proof.part4, MO383941Proof.part5⟩
