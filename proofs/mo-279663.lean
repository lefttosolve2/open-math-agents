import OMAStatements.S_mo_279663

-- Crux. For every universe u and every simplicial commutative monoid X in
-- universe u, the component set of the underlying simplicial set is a
-- commutative monoid for which the vertex-class map is a monoid homomorphism.
-- For every commutative monoid M in universe u and every simplicial monoid
-- morphism f from X to the constant simplicial monoid at M, there is a unique
-- monoid homomorphism g from the components of X to M such that for every
-- n ≥ 0 and every n-simplex x of X, f in degree n takes x to g of the component
-- of the first vertex of x. This factorization is natural in X and M.
namespace OMA.Mo279663

open CategoryTheory Simplicial Opposite
open OMA.S_mo_279663

universe u

private abbrev vertex (X : SimplicialCommMonoid.{u}) := X.obj (op ⦋0⦌)

private abbrev Components (X : SimplicialCommMonoid.{u}) :=
  SSet.π₀ (underlying.obj X)

private def component {X : SimplicialCommMonoid.{u}} (x : vertex X) : Components X :=
  SSet.π₀.mk x

private def mulEdge {X : SimplicialCommMonoid.{u}} {a b c d : vertex X}
    (e : (underlying.obj X).Edge a b) (f : (underlying.obj X).Edge c d) :
    (underlying.obj X).Edge (a * c) (b * d) := by
  let s : X.obj (op ⦋1⦌) := e.edge
  let t : X.obj (op ⦋1⦌) := f.edge
  refine SSet.Edge.mk (s * t) ?_ ?_
  · change X.δ 1 (s * t) = a * c
    exact (X.δ 1).hom.map_mul s t |>.trans (congrArg₂ (· * ·) e.src_eq f.src_eq)
  · change X.δ 0 (s * t) = b * d
    exact (X.δ 0).hom.map_mul s t |>.trans (congrArg₂ (· * ·) e.tgt_eq f.tgt_eq)

private def mulComponentLeft {X : SimplicialCommMonoid.{u}} (a : vertex X) :
    Components X → Components X :=
  SSet.π₀.lift (fun b : vertex X => component (X := X) (a * b))
    (fun _ _ e => SSet.π₀.sound (mulEdge (X := X) (SSet.Edge.id (X := underlying.obj X) a) e))

private def mulComponents {X : SimplicialCommMonoid.{u}} (a b : Components X) :
    Components X :=
  SSet.π₀.lift (fun x : vertex X => mulComponentLeft x b) (by
    intro x y e
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective b
    exact SSet.π₀.sound (mulEdge (X := X) e (SSet.Edge.id (X := underlying.obj X) z))) a

private instance componentsCommMonoid (X : SimplicialCommMonoid.{u}) :
    CommMonoid (Components X) where
  one := component (X := X) 1
  mul := mulComponents
  one_mul a := by
    obtain ⟨a : vertex X, rfl⟩ := SSet.π₀.mk_surjective a
    exact congrArg (component (X := X)) (one_mul a)
  mul_one a := by
    obtain ⟨a : vertex X, rfl⟩ := SSet.π₀.mk_surjective a
    exact congrArg (component (X := X)) (mul_one a)
  mul_assoc a b c := by
    obtain ⟨a : vertex X, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b : vertex X, rfl⟩ := SSet.π₀.mk_surjective b
    obtain ⟨c : vertex X, rfl⟩ := SSet.π₀.mk_surjective c
    exact congrArg (component (X := X)) (mul_assoc a b c)
  mul_comm a b := by
    obtain ⟨a : vertex X, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b : vertex X, rfl⟩ := SSet.π₀.mk_surjective b
    exact congrArg (component (X := X)) (mul_comm a b)

private def componentsFunctor : SimplicialCommMonoid.{u} ⥤ CommMonCat.{u} where
  obj X := CommMonCat.of (Components X)
  map {X Y} f := CommMonCat.ofHom
    { toFun := SSet.mapπ₀ (underlying.map f)
      map_one' := by
        exact congrArg (component (X := Y)) (f.app _).hom.map_one
      map_mul' a b := by
        obtain ⟨a : vertex X, rfl⟩ := SSet.π₀.mk_surjective a
        obtain ⟨b : vertex X, rfl⟩ := SSet.π₀.mk_surjective b
        exact congrArg (component (X := Y)) ((f.app _).hom.map_mul a b) }
  map_id X := CommMonCat.ext fun a => by
    change SSet.mapπ₀ (underlying.map (𝟙 X)) a = a
    rw [underlying.map_id X, SSet.mapπ₀_id_apply]
  map_comp f g := CommMonCat.ext fun a => by
    change SSet.mapπ₀ (underlying.map (f ≫ g)) a =
      SSet.mapπ₀ (underlying.map g) (SSet.mapπ₀ (underlying.map f) a)
    rw [Functor.map_comp, SSet.mapπ₀_comp_apply]

private theorem componentsInverts :
    weakEquivalences.{u}.IsInvertedBy componentsFunctor.{u} := by
  intro X Y f hf
  exact (ConcreteCategory.isIso_iff_bijective _).2 hf.1


private abbrev constants : CommMonCat.{u} ⥤ SimplicialCommMonoid.{u} :=
  Functor.const SimplexCategoryᵒᵖ

private theorem vertexClassEq (X : SimplicialCommMonoid.{u}) (j : SimplexCategory)
    (k : Fin (j.len + 1)) (x : X.obj (op j)) :
    component (X := X) (X.map (SimplexCategory.const ⦋0⦌ j 0).op x) =
      component (X := X) (X.map (SimplexCategory.const ⦋0⦌ j k).op x) := by
  obtain ⟨n⟩ := j
  let f : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe 0 k (Fin.zero_le k)
  apply SSet.π₀.sound
  refine SSet.Edge.mk (X.map f.op x) ?_ ?_
  · change X.map (SimplexCategory.δ (1 : Fin 2)).op (X.map f.op x) = _
    have h : SimplexCategory.δ (1 : Fin 2) ≫ f = SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 :=
      SimplexCategory.Hom.ext_zero_left _ _ rfl
    rw [← h, op_comp, X.map_comp]
    rfl
  · change X.map (SimplexCategory.δ (0 : Fin 2)).op (X.map f.op x) = _
    have h : SimplexCategory.δ (0 : Fin 2) ≫ f = SimplexCategory.const ⦋0⦌ ⦋n⦌ k :=
      SimplexCategory.Hom.ext_zero_left _ _ rfl
    rw [← h, op_comp, X.map_comp]
    rfl

private def toComponents (X : SimplicialCommMonoid.{u}) :
    X ⟶ constants.obj (componentsFunctor.obj X) where
  app j := CommMonCat.ofHom
    { toFun := fun x => component (X := X) (X.map (SimplexCategory.const ⦋0⦌ j.unop 0).op x)
      map_one' := congrArg (component (X := X)) (X.map _).hom.map_one
      map_mul' x y := congrArg (component (X := X)) ((X.map _).hom.map_mul x y) }
  naturality {i j} f := CommMonCat.ext fun x => by
    change component (X := X) (X.map (SimplexCategory.const ⦋0⦌ j.unop 0).op (X.map f x)) =
      component (X := X) (X.map (SimplexCategory.const ⦋0⦌ i.unop 0).op x)
    have h : (SimplexCategory.const ⦋0⦌ i.unop (f.unop.toOrderHom 0)).op =
        f ≫ (SimplexCategory.const ⦋0⦌ j.unop 0).op := by
      rw [← SimplexCategory.const_comp _ f.unop 0, op_comp, Quiver.Hom.op_unop]
    rw [← CommMonCat.comp_apply, ← X.map_comp, ← h]
    exact (vertexClassEq X i.unop _ x).symm

private def componentsUnit : 𝟭 SimplicialCommMonoid.{u} ⟶ componentsFunctor ⋙ constants where
  app := toComponents
  naturality {X Y} f := by
    apply NatTrans.ext
    funext j
    apply CommMonCat.ext
    intro x
    exact congrArg (component (X := Y))
      (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ j.unop 0).op) x).symm

private def fromConstantComponents (M : CommMonCat.{u}) :
    componentsFunctor.obj (constants.obj M) ⟶ M :=
  CommMonCat.ofHom
    { toFun := SSet.π₀.lift (X := underlying.obj (constants.obj M)) (fun x : M => x)
        (fun _ _ e => e.src_eq.symm.trans e.tgt_eq)
      map_one' := rfl
      map_mul' a b := by
        obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
        obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
        rfl }

private def componentsCounit : constants ⋙ componentsFunctor ⟶ 𝟭 CommMonCat.{u} where
  app := fromConstantComponents
  naturality {_ _} f := CommMonCat.ext fun a => by
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    rfl

private def componentsAdj : componentsFunctor.{u} ⊣ constants :=
  Adjunction.mkOfUnitCounit
    { unit := componentsUnit
      counit := componentsCounit
      left_triangle := by
        apply NatTrans.ext
        funext X
        apply CommMonCat.ext
        intro a
        obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
        change component (X := X) (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a) =
          component (X := X) a
        rw [SimplexCategory.const_eq_id, op_id, X.map_id]
        rfl
      right_triangle := by
        apply NatTrans.ext
        funext M
        apply NatTrans.ext
        funext j
        apply CommMonCat.ext
        intro a
        rfl }

private noncomputable abbrev homotopyConstants : CommMonCat.{u} ⥤ Ho.{u} :=
  constants ⋙ weakEquivalences.Q

private noncomputable abbrev homotopyComponents : Ho.{u} ⥤ CommMonCat.{u} :=
  Localization.lift componentsFunctor componentsInverts weakEquivalences.Q

private noncomputable def homotopyConstantsFullyFaithful : homotopyConstants.{u}.FullyFaithful := by
  let W := MorphismProperty.isomorphisms CommMonCat.{u}
  let e : weakEquivalences.Q ⋙ homotopyComponents ≅ componentsFunctor :=
    Localization.fac componentsFunctor componentsInverts weakEquivalences.Q
  letI : (𝟭 CommMonCat.{u}).IsLocalization W := Functor.IsLocalization.for_id W le_rfl
  letI : CatCommSq componentsFunctor weakEquivalences.Q (𝟭 CommMonCat.{u}) homotopyComponents :=
    ⟨Functor.rightUnitor _ ≪≫ e.symm⟩
  letI : CatCommSq constants (𝟭 CommMonCat.{u}) weakEquivalences.Q homotopyConstants :=
    ⟨(Functor.leftUnitor _).symm⟩
  let adj := componentsAdj.localization weakEquivalences.Q weakEquivalences (𝟭 CommMonCat.{u}) W
    homotopyComponents homotopyConstants
  haveI (M : CommMonCat.{u}) : IsIso (componentsAdj.counit.app M) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    constructor
    · intro a b h
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
      exact congrArg SSet.π₀.mk h
    · intro a
      exact ⟨SSet.π₀.mk a, rfl⟩
  haveI (M : CommMonCat.{u}) : IsIso (adj.counit.app M) := by
    change IsIso ((componentsAdj.localization weakEquivalences.Q weakEquivalences
      (𝟭 CommMonCat.{u}) W homotopyComponents homotopyConstants).counit.app
        ((𝟭 CommMonCat.{u}).obj M))
    rw [Adjunction.localization_counit_app]
    infer_instance
  letI : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  exact adj.fullyFaithfulROfIsIsoCounit

private theorem commMonCatNotPreadditive (p : Preadditive CommMonCat.{u}) : False := by
  letI := p
  let A := CommMonCat.of (WithZero PUnit.{u + 1})
  let B := CommMonCat.of (A × A)
  let Z := CommMonCat.of PUnit.{u + 1}
  have zero_apply {M N : CommMonCat.{u}} (x : M) : (0 : M ⟶ N) x = 1 := by
    let f : M ⟶ Z := CommMonCat.ofHom 1
    let g : Z ⟶ N := CommMonCat.ofHom 1
    have h : (𝟙 Z : Z ⟶ Z) = 0 := CommMonCat.ext fun _ => Subsingleton.elim _ _
    have heq : f ≫ g = 0 := by
      rw [← Category.comp_id f, h, Limits.comp_zero, Limits.zero_comp]
    exact (ConcreteCategory.congr_hom heq x).symm
  let p₁ : B ⟶ A := CommMonCat.ofHom (MonoidHom.fst A A)
  let p₂ : B ⟶ A := CommMonCat.ofHom (MonoidHom.snd A A)
  let i₁ : A ⟶ B := CommMonCat.ofHom (MonoidHom.inl A A)
  let i₂ : A ⟶ B := CommMonCat.ofHom (MonoidHom.inr A A)
  let d : A ⟶ B := CommMonCat.ofHom ((MonoidHom.id A).prod (MonoidHom.id A))
  let m : B ⟶ A := CommMonCat.ofHom (mulMonoidHom (α := A))
  have hp₁ : i₁ ≫ p₁ = 𝟙 A := rfl
  have hp₂ : i₂ ≫ p₂ = 𝟙 A := rfl
  have hz₁ : i₂ ≫ p₁ = 0 := CommMonCat.ext fun x => (zero_apply (N := A) x).symm
  have hz₂ : i₁ ≫ p₂ = 0 := CommMonCat.ext fun x => (zero_apply (N := A) x).symm
  have hd : i₁ + i₂ = d := by
    have h₁ : (i₁ + i₂) ≫ p₁ = d ≫ p₁ := by
      rw [Preadditive.add_comp, hp₁, hz₁, add_zero]
      rfl
    have h₂ : (i₁ + i₂) ≫ p₂ = d ≫ p₂ := by
      rw [Preadditive.add_comp, hp₂, hz₂, zero_add]
      rfl
    exact CommMonCat.ext fun x =>
      Prod.ext (ConcreteCategory.congr_hom h₁ x) (ConcreteCategory.congr_hom h₂ x)
  have hm₁ : i₁ ≫ m = 𝟙 A := CommMonCat.ext fun x => mul_one x
  have hm₂ : i₂ ≫ m = 𝟙 A := CommMonCat.ext fun x => one_mul x
  have he : d ≫ m = 𝟙 A := CommMonCat.ext fun x => by
    change x * x = x
    have hx : x = 0 ∨ x = 1 := by
      cases x with
      | none => exact Or.inl rfl
      | some x => cases x; exact Or.inr rfl
    rcases hx with hx | hx <;> simp only [hx, zero_mul, one_mul]
  have hIdem : (𝟙 A : A ⟶ A) + 𝟙 A = 𝟙 A := by
    calc
      (𝟙 A : A ⟶ A) + 𝟙 A = (i₁ + i₂) ≫ m := by
        rw [Preadditive.add_comp, hm₁, hm₂]
      _ = 𝟙 A := by rw [hd, he]
  have hh : (𝟙 A : A ⟶ A) = 0 := by
    apply add_left_cancel (a := (𝟙 A : A ⟶ A))
    simpa only [add_zero] using hIdem
  exact zero_ne_one ((ConcreteCategory.congr_hom hh (0 : A)).trans (zero_apply (N := A) (0 : A)))

end OMA.Mo279663

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279663.main) := by
  rintro ⟨T⟩
  letI := T.preadditive
  exact OMA.Mo279663.commMonCatNotPreadditive
    (CategoryTheory.Preadditive.ofFullyFaithful OMA.Mo279663.homotopyConstantsFullyFaithful)
