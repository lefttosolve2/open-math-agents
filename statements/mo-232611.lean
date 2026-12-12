import Mathlib

/-!
# MathOverflow 232611: Preprojective Algebra and Orbit Category for Disjoint Unions of Quivers

Let `Q` be a finite family of finite quivers over a field `k`, with path algebras `kQ_i` and
preprojective algebras `Π_i`. Assuming Keller's equivalence (Section 7.3 of *On Triangulated
Orbit Categories*) `proj Π_i ≃ D^b(kQ_i) / τ_i` on each component `Q_i` (which holds whenever
each `Q_i` is a Dynkin quiver), we state that the same `k`-linear equivalence holds for the
disjoint union quiver `⨆ i, Q_i` (with existence of the Serre functor and AR orbit action on
the disjoint union, and equivalence for every Serre functor and AR orbit action).
-/

namespace OMA.S_mo_232611

open CategoryTheory
open scoped ModuleCat DirectSum

universe u

/-- Vertex type of the disjoint union of an indexed family of quivers. -/
abbrev DisjointQuiver {I : Type u} (Q : I → Type u) : Type u :=
  Σ i : I, Q i

/-- Arrows of the disjoint union quiver live exclusively within the same connected component. -/
def DisjointHom {I : Type u} [DecidableEq I] (Q : I → Type u)
    [∀ i, Quiver.{u} (Q i)] (x y : DisjointQuiver Q) : Type u :=
  Σ h : PLift (x.1 = y.1), (h.down ▸ x.2) ⟶ y.2

instance instQuiverDisjoint {I : Type u} [DecidableEq I] (Q : I → Type u)
    [∀ i, Quiver.{u} (Q i)] : Quiver.{u} (DisjointQuiver Q) :=
  ⟨DisjointHom Q⟩

instance instFintypeDisjointHom {I : Type u} [DecidableEq I] (Q : I → Type u)
    [∀ i, Quiver.{u} (Q i)] [∀ i (x y : Q i), Fintype (x ⟶ y)]
    (x y : DisjointQuiver Q) : Fintype (x ⟶ y) :=
  Sigma.instFintype

/-- The doubled quiver `Q̄` of a quiver `V`, adding a reverse arrow `a* : y ⟶ x` for each
arrow `a : x ⟶ y`. -/
structure DoubledQuiver (V : Type u) where
  /-- Underlying vertex of `V`. -/
  val : V

instance instQuiverDoubled (V : Type u) [Quiver.{u} V] :
    Quiver.{u} (DoubledQuiver V) :=
  ⟨fun x y => (x.val ⟶ y.val) ⊕ (y.val ⟶ x.val)⟩

instance instFintypeDoubled (V : Type u) [Fintype V] : Fintype (DoubledQuiver V) :=
  Fintype.ofEquiv V ⟨DoubledQuiver.mk, DoubledQuiver.val, fun _ => rfl, fun _ => rfl⟩

/-- Generators of the free algebra presenting the path algebra: vertices and arrows. -/
abbrev QuiverGen (V : Type u) [Quiver.{u} V] : Type u :=
  V ⊕ (Σ x y : V, x ⟶ y)

/-- Free algebra generator corresponding to a vertex idempotent `e_v`. -/
def vertexGen (k : Type u) [Field k] (V : Type u) [Quiver.{u} V] (v : V) :
    FreeAlgebra k (QuiverGen V) :=
  FreeAlgebra.ι k (Sum.inl v)

/-- Free algebra generator corresponding to an arrow `a : x ⟶ y`. -/
def arrowGen (k : Type u) [Field k] (V : Type u) [Quiver.{u} V] {x y : V} (a : x ⟶ y) :
    FreeAlgebra k (QuiverGen V) :=
  FreeAlgebra.ι k (Sum.inr ⟨x, y, a⟩)

/-- Defining relations of the path algebra `kV` of a finite quiver `V`. -/
inductive PathRel (k : Type u) [Field k] (V : Type u) [Quiver.{u} V] [Fintype V] :
    FreeAlgebra k (QuiverGen V) → FreeAlgebra k (QuiverGen V) → Prop
  | idemp (v : V) :
      PathRel k V (vertexGen k V v * vertexGen k V v) (vertexGen k V v)
  | orth {v w : V} (h : v ≠ w) :
      PathRel k V (vertexGen k V v * vertexGen k V w) 0
  | sum_one :
      PathRel k V (∑ v : V, vertexGen k V v) 1
  | target_mul {x y : V} (a : x ⟶ y) :
      PathRel k V (vertexGen k V y * arrowGen k V a) (arrowGen k V a)
  | mul_source {x y : V} (a : x ⟶ y) :
      PathRel k V (arrowGen k V a * vertexGen k V x) (arrowGen k V a)

/-- The path algebra `kV` of a finite quiver `V` over a field `k`. -/
abbrev PathAlgebra (k : Type u) [Field k] (V : Type u) [Quiver.{u} V] [Fintype V] : Type u :=
  RingQuot (PathRel k V)

/-- Image of an original arrow `a : x ⟶ y` in the path algebra of the doubled quiver. -/
def doubledArrow (k : Type u) [Field k] (V : Type u) [Quiver.{u} V] [Fintype V]
    {x y : V} (a : x ⟶ y) : PathAlgebra k (DoubledQuiver V) :=
  RingQuot.mkAlgHom k (PathRel k (DoubledQuiver V))
    (arrowGen k (DoubledQuiver V) (x := ⟨x⟩) (y := ⟨y⟩) (Sum.inl a))

/-- Image of the reverse arrow `a* : y ⟶ x` in the path algebra of the doubled quiver. -/
def doubledArrowRev (k : Type u) [Field k] (V : Type u) [Quiver.{u} V] [Fintype V]
    {x y : V} (a : x ⟶ y) : PathAlgebra k (DoubledQuiver V) :=
  RingQuot.mkAlgHom k (PathRel k (DoubledQuiver V))
    (arrowGen k (DoubledQuiver V) (x := ⟨y⟩) (y := ⟨x⟩) (Sum.inr a))

/-- Vertex-`v` preprojective relation element `∑_{a : v ⟶ w} a* a - ∑_{b : u ⟶ v} b b*`. -/
def preprojRelElem (k : Type u) [Field k] (V : Type u) [Quiver.{u} V]
    [Fintype V] [∀ x y : V, Fintype (x ⟶ y)] (v : V) :
    PathAlgebra k (DoubledQuiver V) :=
  (∑ w : V, ∑ a : v ⟶ w, doubledArrowRev k V a * doubledArrow k V a) -
    (∑ u : V, ∑ b : u ⟶ v, doubledArrow k V b * doubledArrowRev k V b)

/-- Defining relations of the preprojective algebra `Π(V)`. -/
inductive PreprojRel (k : Type u) [Field k] (V : Type u) [Quiver.{u} V]
    [Fintype V] [∀ x y : V, Fintype (x ⟶ y)] :
    PathAlgebra k (DoubledQuiver V) → PathAlgebra k (DoubledQuiver V) → Prop
  | vertex (v : V) : PreprojRel k V (preprojRelElem k V v) 0

/-- The preprojective algebra `Π(V)` of a finite quiver `V` over a field `k`. -/
abbrev PreprojectiveAlgebra (k : Type u) [Field k] (V : Type u) [Quiver.{u} V]
    [Fintype V] [∀ x y : V, Fintype (x ⟶ y)] : Type u :=
  RingQuot (PreprojRel k V)

/-- Object property of finitely generated projective `R`-modules. -/
def isFinProj (R : Type u) [Ring R] : ObjectProperty (ModuleCat.{u} R) :=
  fun M => Module.Finite R M ∧ Module.Projective R M

/-- The category `proj R` of finitely generated projective `R`-modules. -/
abbrev ProjMod (R : Type u) [Ring R] : Type (u + 1) :=
  (isFinProj R).FullSubcategory

/-- Canonical `HasDerivedCategory` instance for `ModuleCat.{u} A`. -/
noncomputable instance stdHasDerived (A : Type u) [Ring A] :
    HasDerivedCategory.{u + 1} (ModuleCat.{u} A) :=
  HasDerivedCategory.standard (ModuleCat.{u} A)

/-- Object property of bounded complexes with finite-dimensional `k`-vector-space homology
in `DerivedCategory (ModuleCat A)`. -/
def boundedFinDimProp (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    ObjectProperty (DerivedCategory (ModuleCat.{u} A)) :=
  fun X =>
    DerivedCategory.TStructure.t.bounded X ∧
    ∀ n : ℤ, Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj X)

/-- The bounded derived category `D^b(A)` (bounded complexes with finite-dimensional homology). -/
abbrev BoundedDerived (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    Type (u + 1) :=
  (boundedFinDimProp k A).FullSubcategory

instance instBoundedFinDimStableShift (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    (boundedFinDimProp k A).IsStableUnderShift ℤ where
  isStableUnderShiftBy a :=
    { le_shift := fun X hX =>
        ⟨DerivedCategory.TStructure.t.bounded.le_shift a X hX.1,
          fun n =>
            letI : Module.Finite k
                ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (a + n)).obj X) := hX.2 (a + n)
            let e : ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj (X⟦a⟧)) ≅
                ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (a + n)).obj X) :=
              ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).shiftIso
                a n (a + n) rfl).app X
            let f : ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (a + n)).obj X) ≃ₗ[k]
                ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj (X⟦a⟧)) :=
              { toAddEquiv := e.symm.toLinearEquiv.toAddEquiv
                map_smul' := fun r x => e.symm.toLinearEquiv.map_smul (algebraMap k A r) x }
            Module.Finite.equiv f⟩ }

/-- A `k`-linear autoequivalence `S` is a Serre functor on `C` if there exists a natural
`k`-linear isomorphism `Dual k (Y ⟶ X) ≃ₗ[k] (X ⟶ S Y)`. -/
def IsSerreFunctor (k : Type u) [Field k] (C : Type*) [Category* C] [Preadditive C] [Linear k C]
    (S : C ≌ C) : Prop :=
  Nonempty (
    { φ : ∀ (X Y : C), Module.Dual k (Y ⟶ X) ≃ₗ[k] (X ⟶ S.functor.obj Y) //
      (∀ {X' X Y : C} (f : X' ⟶ X) (α : Module.Dual k (Y ⟶ X)),
        φ X' Y (α.comp (Linear.rightComp k Y f)) = f ≫ φ X Y α) ∧
      (∀ {X Y Y' : C} (h : Y ⟶ Y') (α : Module.Dual k (Y ⟶ X)),
        φ X Y' (α.comp (Linear.leftComp k X h)) = φ X Y α ≫ S.functor.map h) })

/-- The canonical triangulated shift on `BoundedDerived k A`. -/
noncomputable abbrev derivedShift (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    HasShift (BoundedDerived k A) ℤ :=
  (boundedFinDimProp k A).hasShift

/-- The Auslander-Reiten translation `τ = S ∘ [-1]` associated to a Serre functor `S` and an
explicit ambient triangulated shift `hShift` on `C`. -/
noncomputable def arTranslation {C : Type*} [Category* C] (hShift : HasShift C ℤ) (S : C ≌ C) :
    C ≌ C :=
  letI := hShift
  (shiftEquiv C (-1 : ℤ)).trans S

/-- A coherent `ℤ`-action `h : HasShift C ℤ` is a `k`-linear orbit action generated by `F`
if its degree-`1` functor is naturally isomorphic to `F.functor` and all shifts are `k`-linear. -/
def IsOrbitAction (k : Type u) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    (F : C ≌ C) (h : HasShift C ℤ) : Prop :=
  Nonempty ((@shiftFunctor C ℤ _ _ h 1) ≅ F.functor) ∧
  (∀ n : ℤ, (@shiftFunctor C ℤ _ _ h n).Additive) ∧
  (∀ n : ℤ, (@shiftFunctor C ℤ _ _ h n).Linear k)

/-- Objects of Keller's orbit category `C / h` for a coherent `ℤ`-action `h`. -/
structure OrbitCat (k : Type u) [Field k] (C : Type*) [Category* C] [Preadditive C] [Linear k C]
    (h : HasShift C ℤ) where
  /-- Underlying object of `C`. -/
  as : C

/-- Morphism space `⨁_{n : ℤ} Hom_C(X, Y⟦n⟧)` in the orbit category. -/
abbrev OrbitHom (k : Type u) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    (h : HasShift C ℤ) (X Y : OrbitCat k C h) : Type _ :=
  ⨁ n : ℤ, @ShiftedHom C _ ℤ _ h X.as Y.as n

/-- Degree-`(a, b)` component of orbit composition as a `k`-linear map. -/
noncomputable def orbitCompStep₂ (k : Type u) [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] (h : HasShift C ℤ)
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ h n).Additive]
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ h n).Linear k]
    (X Y Z : OrbitCat k C h) (a : ℤ) (f : @ShiftedHom C _ ℤ _ h X.as Y.as a) (b : ℤ) :
    @ShiftedHom C _ ℤ _ h Y.as Z.as b →ₗ[k] OrbitHom k h X Z :=
  letI := h
  { toFun := fun g =>
      DirectSum.lof k ℤ (fun n => ShiftedHom X.as Z.as n) (b + a) (f.comp g rfl)
    map_add' := fun g₁ g₂ =>
      (congrArg (DirectSum.lof k ℤ (fun n => ShiftedHom X.as Z.as n) (b + a))
        (ShiftedHom.comp_add f g₁ g₂ rfl)).trans
        (map_add (DirectSum.lof k ℤ (fun n => ShiftedHom X.as Z.as n) (b + a)) _ _)
    map_smul' := fun r g =>
      (congrArg (DirectSum.lof k ℤ (fun n => ShiftedHom X.as Z.as n) (b + a))
        (ShiftedHom.comp_smul r f g rfl)).trans
        (map_smul (DirectSum.lof k ℤ (fun n => ShiftedHom X.as Z.as n) (b + a)) r _) }

/-- Degree-`a` component of orbit composition as a `k`-linear map. -/
noncomputable def orbitCompStep (k : Type u) [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] (h : HasShift C ℤ)
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ h n).Additive]
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ h n).Linear k]
    (X Y Z : OrbitCat k C h) (a : ℤ) :
    @ShiftedHom C _ ℤ _ h X.as Y.as a →ₗ[k] OrbitHom k h Y Z →ₗ[k] OrbitHom k h X Z :=
  letI := h
  { toFun := fun f => DirectSum.toModule k ℤ _ (orbitCompStep₂ k h X Y Z a f)
    map_add' := fun f₁ f₂ =>
      DirectSum.linearMap_ext k fun b => LinearMap.ext fun g =>
        (DirectSum.toModule_lof (φ := orbitCompStep₂ k h X Y Z a (f₁ + f₂)) k b g).trans
          (((congrArg (DirectSum.lof k ℤ (fun n => ShiftedHom X.as Z.as n) (b + a))
            (ShiftedHom.add_comp f₁ f₂ g rfl)).trans
            (map_add (DirectSum.lof k ℤ (fun n => ShiftedHom X.as Z.as n) (b + a)) _ _)).trans
            (congrArg₂ (· + ·)
              (DirectSum.toModule_lof (φ := orbitCompStep₂ k h X Y Z a f₁) k b g).symm
              (DirectSum.toModule_lof (φ := orbitCompStep₂ k h X Y Z a f₂) k b g).symm))
    map_smul' := fun r f =>
      DirectSum.linearMap_ext k fun b => LinearMap.ext fun g =>
        (DirectSum.toModule_lof (φ := orbitCompStep₂ k h X Y Z a (r • f)) k b g).trans
          (((congrArg (DirectSum.lof k ℤ (fun n => ShiftedHom X.as Z.as n) (b + a))
            (ShiftedHom.smul_comp r f g rfl)).trans
            (map_smul (DirectSum.lof k ℤ (fun n => ShiftedHom X.as Z.as n) (b + a)) r _)).trans
            (congrArg (r • ·)
              (DirectSum.toModule_lof (φ := orbitCompStep₂ k h X Y Z a f) k b g).symm)) }

/-- Bilinear `k`-linear composition map on `OrbitHom`. -/
noncomputable def orbitCompLin (k : Type u) [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] (h : HasShift C ℤ)
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ h n).Additive]
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ h n).Linear k]
    (X Y Z : OrbitCat k C h) :
    OrbitHom k h X Y →ₗ[k] OrbitHom k h Y Z →ₗ[k] OrbitHom k h X Z :=
  letI := h
  DirectSum.toModule k ℤ _ (orbitCompStep k h X Y Z)

/-- Identity morphism in degree `0` of the orbit category. -/
noncomputable def orbitId (k : Type u) [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] (h : HasShift C ℤ) (X : OrbitCat k C h) :
    OrbitHom k h X X :=
  letI := h
  DirectSum.lof k ℤ (fun n => ShiftedHom X.as X.as n) (0 : ℤ)
    (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 X.as))

noncomputable instance instCategoryOrbitCat (k : Type u) [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] (h : HasShift C ℤ)
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ h n).Additive]
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ h n).Linear k] :
    Category (OrbitCat k C h) where
  Hom X Y := OrbitHom k h X Y
  id X := orbitId k h X
  comp f g := orbitCompLin k h _ _ _ f g
  id_comp {X Y} f :=
    letI := h
    let ofEq {a b : ℤ} (heq : a = b) {x : ShiftedHom X.as Y.as a}
        {y : ShiftedHom X.as Y.as b} (hxy : heq ▸ x = y) :
        DirectSum.of (ShiftedHom X.as Y.as) a x = DirectSum.of (ShiftedHom X.as Y.as) b y :=
      match b, heq, y, hxy with | _, rfl, _, rfl => rfl
    let compCast {A B D : C} {a b c c' : ℤ} (u : ShiftedHom A B a) (v : ShiftedHom B D b)
        (hab : b + a = c) (hc : c = c') : hc ▸ u.comp v hab = u.comp v (hab.trans hc) :=
      match c', hc with | _, rfl => rfl
    DirectSum.induction_on f
      (map_zero (orbitCompLin k h X X Y (orbitId k h X)))
      (fun b g =>
        (congrArg (fun (u : OrbitHom k h X Y →ₗ[k] OrbitHom k h X Y) =>
            u (DirectSum.lof k ℤ _ b g))
          (DirectSum.toModule_lof (φ := orbitCompStep k h X X Y) k (0 : ℤ)
            (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 X.as)))).trans
          ((DirectSum.toModule_lof
              (φ := orbitCompStep₂ k h X X Y (0 : ℤ) (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 X.as)))
              k b g).trans
            (ofEq (add_zero b)
              ((compCast (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 X.as)) g rfl (add_zero b)).trans
                (ShiftedHom.mk₀_id_comp (0 : ℤ) rfl g)))))
      (fun f₁ f₂ ih₁ ih₂ =>
        (map_add (orbitCompLin k h X X Y (orbitId k h X)) f₁ f₂).trans (congrArg₂ (· + ·) ih₁ ih₂))
  comp_id {X Y} f :=
    letI := h
    let ofEq {a b : ℤ} (heq : a = b) {x : ShiftedHom X.as Y.as a}
        {y : ShiftedHom X.as Y.as b} (hxy : heq ▸ x = y) :
        DirectSum.of (ShiftedHom X.as Y.as) a x = DirectSum.of (ShiftedHom X.as Y.as) b y :=
      match b, heq, y, hxy with | _, rfl, _, rfl => rfl
    let compCast {A B D : C} {a b c c' : ℤ} (u : ShiftedHom A B a) (v : ShiftedHom B D b)
        (hab : b + a = c) (hc : c = c') : hc ▸ u.comp v hab = u.comp v (hab.trans hc) :=
      match c', hc with | _, rfl => rfl
    DirectSum.induction_on f
      (congrArg (fun (u : OrbitHom k h Y Y →ₗ[k] OrbitHom k h X Y) => u (orbitId k h Y))
        (map_zero (orbitCompLin k h X Y Y)))
      (fun a g =>
        (congrArg (fun (u : OrbitHom k h Y Y →ₗ[k] OrbitHom k h X Y) => u (orbitId k h Y))
          (DirectSum.toModule_lof (φ := orbitCompStep k h X Y Y) k a g)).trans
          ((DirectSum.toModule_lof (φ := orbitCompStep₂ k h X Y Y a g) k (0 : ℤ)
              (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 Y.as))).trans
            (ofEq (zero_add a)
              ((compCast g (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 Y.as)) rfl (zero_add a)).trans
                (ShiftedHom.comp_mk₀_id g (0 : ℤ) rfl)))))
      (fun f₁ f₂ ih₁ ih₂ =>
        (congrArg (fun (u : OrbitHom k h Y Y →ₗ[k] OrbitHom k h X Y) => u (orbitId k h Y))
          (map_add (orbitCompLin k h X Y Y) f₁ f₂)).trans (congrArg₂ (· + ·) ih₁ ih₂))
  assoc {W X Y Z} f g l :=
    letI := h
    let ofEq {a b : ℤ} (heq : a = b) {x : ShiftedHom W.as Z.as a}
        {y : ShiftedHom W.as Z.as b} (hxy : heq ▸ x = y) :
        DirectSum.of (ShiftedHom W.as Z.as) a x = DirectSum.of (ShiftedHom W.as Z.as) b y :=
      match b, heq, y, hxy with | _, rfl, _, rfl => rfl
    let compCast {A B D : C} {a b c c' : ℤ} (u : ShiftedHom A B a) (v : ShiftedHom B D b)
        (hab : b + a = c) (hc : c = c') : hc ▸ u.comp v hab = u.comp v (hab.trans hc) :=
      match c', hc with | _, rfl => rfl
    let evalComp {A B D : OrbitCat k C h} (a b : ℤ)
        (u : ShiftedHom A.as B.as a) (v : ShiftedHom B.as D.as b) :
        orbitCompLin k h A B D (DirectSum.of _ a u) (DirectSum.of _ b v) =
          DirectSum.of _ (b + a) (u.comp v rfl) :=
      (congrArg (fun (m : OrbitHom k h B D →ₗ[k] OrbitHom k h A D) =>
          m (DirectSum.lof k ℤ _ b v))
        (DirectSum.toModule_lof (φ := orbitCompStep k h A B D) k a u)).trans
        (DirectSum.toModule_lof (φ := orbitCompStep₂ k h A B D a u) k b v)
    DirectSum.induction_on f
      ((congrArg (fun x => orbitCompLin k h W Y Z x l)
        (congrArg (fun (m : OrbitHom k h X Y →ₗ[k] OrbitHom k h W Y) => m g)
          (map_zero (orbitCompLin k h W X Y)))).trans
        ((congrArg (fun (m : OrbitHom k h Y Z →ₗ[k] OrbitHom k h W Z) => m l)
          (map_zero (orbitCompLin k h W Y Z))).trans
          (congrArg (fun (m : OrbitHom k h X Z →ₗ[k] OrbitHom k h W Z) =>
            m (orbitCompLin k h X Y Z g l)) (map_zero (orbitCompLin k h W X Z))).symm))
      (fun a u =>
        DirectSum.induction_on g
          ((congrArg (fun x => orbitCompLin k h W Y Z x l)
            (map_zero (orbitCompLin k h W X Y (DirectSum.of _ a u)))).trans
            ((congrArg (fun (m : OrbitHom k h Y Z →ₗ[k] OrbitHom k h W Z) => m l)
              (map_zero (orbitCompLin k h W Y Z))).trans
              ((map_zero (orbitCompLin k h W X Z (DirectSum.of _ a u))).symm.trans
                (congrArg (orbitCompLin k h W X Z (DirectSum.of _ a u))
                  (congrArg (fun (m : OrbitHom k h Y Z →ₗ[k] OrbitHom k h X Z) => m l)
                    (map_zero (orbitCompLin k h X Y Z))).symm))))
          (fun b v =>
            DirectSum.induction_on l
              ((map_zero (orbitCompLin k h W Y Z
                  (orbitCompLin k h W X Y (DirectSum.of _ a u) (DirectSum.of _ b v)))).trans
                ((map_zero (orbitCompLin k h W X Z (DirectSum.of _ a u))).symm.trans
                  (congrArg (orbitCompLin k h W X Z (DirectSum.of _ a u))
                    (map_zero (orbitCompLin k h X Y Z (DirectSum.of _ b v))).symm)))
              (fun c w =>
                let lhs :=
                  (congrArg (fun x => orbitCompLin k h W Y Z x (DirectSum.of _ c w))
                    (evalComp a b u v)).trans (evalComp (b + a) c (u.comp v rfl) w)
                let rhs :=
                  (congrArg (fun y => orbitCompLin k h W X Z (DirectSum.of _ a u) y)
                    (evalComp b c v w)).trans (evalComp a (c + b) u (v.comp w rfl))
                lhs.trans ((ofEq (add_assoc c b a).symm
                  ((compCast (u.comp v rfl) w rfl (add_assoc c b a).symm).trans
                    (ShiftedHom.comp_assoc u v w rfl rfl rfl))).trans rhs.symm))
              (fun l₁ l₂ ih₁ ih₂ =>
                (map_add (orbitCompLin k h W Y Z
                    (orbitCompLin k h W X Y (DirectSum.of _ a u) (DirectSum.of _ b v))) l₁ l₂).trans
                  ((congrArg₂ (· + ·) ih₁ ih₂).trans
                    ((map_add (orbitCompLin k h W X Z (DirectSum.of _ a u)) _ _).symm.trans
                      (congrArg (orbitCompLin k h W X Z (DirectSum.of _ a u))
                        (map_add (orbitCompLin k h X Y Z (DirectSum.of _ b v)) l₁ l₂).symm)))))
          (fun g₁ g₂ ih₁ ih₂ =>
            (congrArg (fun x => orbitCompLin k h W Y Z x l)
              (map_add (orbitCompLin k h W X Y (DirectSum.of _ a u)) g₁ g₂)).trans
              ((congrArg (fun (m : OrbitHom k h Y Z →ₗ[k] OrbitHom k h W Z) => m l)
                (map_add (orbitCompLin k h W Y Z) _ _)).trans
                ((congrArg₂ (· + ·) ih₁ ih₂).trans
                  ((map_add (orbitCompLin k h W X Z (DirectSum.of _ a u)) _ _).symm.trans
                    (congrArg (orbitCompLin k h W X Z (DirectSum.of _ a u))
                      (congrArg (fun (m : OrbitHom k h Y Z →ₗ[k] OrbitHom k h X Z) => m l)
                        (map_add (orbitCompLin k h X Y Z) g₁ g₂)).symm))))))
      (fun f₁ f₂ ih₁ ih₂ =>
        (congrArg (fun x => orbitCompLin k h W Y Z x l)
          (congrArg (fun (m : OrbitHom k h X Y →ₗ[k] OrbitHom k h W Y) => m g)
            (map_add (orbitCompLin k h W X Y) f₁ f₂))).trans
          ((congrArg (fun (m : OrbitHom k h Y Z →ₗ[k] OrbitHom k h W Z) => m l)
            (map_add (orbitCompLin k h W Y Z) _ _)).trans
            ((congrArg₂ (· + ·) ih₁ ih₂).trans
              (congrArg (fun (m : OrbitHom k h X Z →ₗ[k] OrbitHom k h W Z) =>
                m (orbitCompLin k h X Y Z g l))
                (map_add (orbitCompLin k h W X Z) f₁ f₂)).symm)))

noncomputable instance instPreadditiveOrbitCat (k : Type u) [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] (h : HasShift C ℤ)
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ h n).Additive]
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ h n).Linear k] :
    Preadditive (OrbitCat k C h) :=
  { homGroup := fun X Y => inferInstanceAs (AddCommGroup (OrbitHom k h X Y))
    add_comp := fun X Y Z (f₁ f₂ : OrbitHom k h X Y) (g : OrbitHom k h Y Z) =>
      congrArg (fun (u : OrbitHom k h Y Z →ₗ[k] OrbitHom k h X Z) => u g)
        (map_add (orbitCompLin k h X Y Z) f₁ f₂)
    comp_add := fun X Y Z (f : OrbitHom k h X Y) (g₁ g₂ : OrbitHom k h Y Z) =>
      map_add (orbitCompLin k h X Y Z f) g₁ g₂ }

noncomputable instance instLinearOrbitCat (k : Type u) [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] (h : HasShift C ℤ)
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ h n).Additive]
    [∀ n : ℤ, (@shiftFunctor C ℤ _ _ h n).Linear k] :
    Linear k (OrbitCat k C h) :=
  { homModule := fun X Y => inferInstanceAs (Module k (OrbitHom k h X Y))
    smul_comp := fun X Y Z r (f : OrbitHom k h X Y) (g : OrbitHom k h Y Z) =>
      congrArg (fun (u : OrbitHom k h Y Z →ₗ[k] OrbitHom k h X Z) => u g)
        (map_smul (orbitCompLin k h X Y Z) r f)
    comp_smul := fun X Y Z (f : OrbitHom k h X Y) r (g : OrbitHom k h Y Z) =>
      map_smul (orbitCompLin k h X Y Z f) r g }

/-- For any finite disjoint union of finite quivers `Q_i` over a field `k`, if each component
`Q_i` has a Serre functor `S_i`, a coherent `k`-linear AR orbit action `hτ_i`, and satisfies
Keller's equivalence `proj Π(Q_i) ≃ D^b(kQ_i) / τ_i` (as holds for all Dynkin quivers by
Section 7.3 of Keller's *On Triangulated Orbit Categories*), then `D^b(k(⨆ i, Q_i))` admits
a Serre functor and AR orbit action, and for every Serre functor `S_tot` and AR orbit action
`hτ_tot` on `D^b(k(⨆ i, Q_i))`, the `k`-linear equivalence
`proj Π(⨆ i, Q_i) ≃ D^b(k(⨆ i, Q_i)) / τ_tot` holds. -/
theorem main :
    ∀ {k : Type u} [Field k]
      {I : Type u} [Fintype I] [DecidableEq I]
      (Q : I → Type u) [∀ i, Quiver.{u} (Q i)]
      [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
      [∀ i (x y : Q i), Fintype (x ⟶ y)]
      (S : ∀ i, BoundedDerived k (PathAlgebra k (Q i)) ≌ BoundedDerived k (PathAlgebra k (Q i)))
      [∀ i, (S i).functor.Additive] [∀ i, (S i).functor.Linear k]
      (hτ : ∀ i, HasShift (BoundedDerived k (PathAlgebra k (Q i))) ℤ)
      [∀ i (n : ℤ),
        (@shiftFunctor (BoundedDerived k (PathAlgebra k (Q i))) ℤ _ _ (hτ i) n).Additive]
      [∀ i (n : ℤ),
        (@shiftFunctor (BoundedDerived k (PathAlgebra k (Q i))) ℤ _ _ (hτ i) n).Linear k],
      (∀ i, IsSerreFunctor k (BoundedDerived k (PathAlgebra k (Q i))) (S i)) →
      (∀ i, IsOrbitAction k (arTranslation (derivedShift k (PathAlgebra k (Q i))) (S i))
          (hτ i)) →
      (∀ i, ∃ E : ProjMod (PreprojectiveAlgebra k (Q i)) ≌
          OrbitCat k (BoundedDerived k (PathAlgebra k (Q i))) (hτ i),
          E.functor.Additive ∧ E.functor.Linear k) →
      (∃ (S_tot : BoundedDerived k (PathAlgebra k (DisjointQuiver Q)) ≌
            BoundedDerived k (PathAlgebra k (DisjointQuiver Q)))
          (_ : S_tot.functor.Additive) (_ : S_tot.functor.Linear k)
          (hτ_tot : HasShift (BoundedDerived k (PathAlgebra k (DisjointQuiver Q))) ℤ),
          IsSerreFunctor k (BoundedDerived k (PathAlgebra k (DisjointQuiver Q))) S_tot ∧
          IsOrbitAction k
            (arTranslation (derivedShift k (PathAlgebra k (DisjointQuiver Q))) S_tot) hτ_tot) ∧
      (∀ (S_tot : BoundedDerived k (PathAlgebra k (DisjointQuiver Q)) ≌
            BoundedDerived k (PathAlgebra k (DisjointQuiver Q)))
          [S_tot.functor.Additive] [S_tot.functor.Linear k]
          (hτ_tot : HasShift (BoundedDerived k (PathAlgebra k (DisjointQuiver Q))) ℤ)
          [∀ n : ℤ, (@shiftFunctor (BoundedDerived k (PathAlgebra k (DisjointQuiver Q)))
            ℤ _ _ hτ_tot n).Additive]
          [∀ n : ℤ, (@shiftFunctor (BoundedDerived k (PathAlgebra k (DisjointQuiver Q)))
            ℤ _ _ hτ_tot n).Linear k],
          IsSerreFunctor k (BoundedDerived k (PathAlgebra k (DisjointQuiver Q))) S_tot →
          IsOrbitAction k
            (arTranslation (derivedShift k (PathAlgebra k (DisjointQuiver Q))) S_tot) hτ_tot →
          ∃ E : ProjMod (PreprojectiveAlgebra k (DisjointQuiver Q)) ≌
            OrbitCat k (BoundedDerived k (PathAlgebra k (DisjointQuiver Q))) hτ_tot,
            E.functor.Additive ∧ E.functor.Linear k) := by
  sorry

end OMA.S_mo_232611
