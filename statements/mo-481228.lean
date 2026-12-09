import Mathlib

/-!
# The induced map between pushouts in an exact infinity-category

Source: https://mathoverflow.net/questions/481228

Let `(C, M, E)` be an exact `∞`-category in the sense of Dyckerhoff and Kapranov,
*Higher Segal Spaces* (`arXiv:1212.3563`, Definition 7.2.1, p. 116). Given a cofibration `F`
between two homotopy pushout diagrams in `C`, is the induced morphism between their pushouts
necessarily a cofibration?
-/

namespace OMA.S_mo_481228

open CategoryTheory CategoryTheory.Limits Simplicial SSet

universe u

/-- Universe-lifted preorder instance on `ULift.{u} P`. -/
instance instPreorderULift {P : Type} [Preorder P] : Preorder (ULift.{u} P) :=
  Preorder.lift ULift.down

/-- Universe-lifted nerve of a small preorder `P`, living in `SSet.{u}`. -/
noncomputable abbrev posetNerve (P : Type) [Preorder P] : SSet.{u} :=
  nerve (ULift.{u} P)

/-- Functoriality of `posetNerve` for monotone maps. -/
noncomputable def posetNerveMap {P Q : Type} [Preorder P] [Preorder Q]
    (f : P →o Q) : posetNerve.{u} P ⟶ posetNerve.{u} Q :=
  nerveMap (Monotone.functor (fun _ _ h => f.monotone h))

/-- The indexing poset `[1] × [1]` for commutative squares in an `∞`-category. -/
abbrev SquarePoset : Type := Fin 2 × Fin 2

/-- The indexing subposet `{(0, 0), (0, 1), (1, 0)}` modeling the pushout-diagram horn `Λ²₀`. -/
abbrev SpanPoset : Type := {p : SquarePoset // p ≠ (1, 1)}

/-- The indexing subposet `{(0, 1), (1, 0), (1, 1)}` modeling the pullback-diagram horn `Λ²₂`. -/
abbrev CospanPoset : Type := {p : SquarePoset // p ≠ (0, 0)}

/-- The simplicial set modeling span diagrams `Λ²₀` in universe `u`. -/
noncomputable abbrev spanSSet : SSet.{u} := posetNerve.{u} SpanPoset

/-- The simplicial set modeling cospan diagrams `Λ²₂` in universe `u`. -/
noncomputable abbrev cospanSSet : SSet.{u} := posetNerve.{u} CospanPoset

/-- The simplicial set modeling squares `Δ[1] × Δ[1]` in universe `u`. -/
noncomputable abbrev squareSSet : SSet.{u} := posetNerve.{u} SquarePoset

/-- Simplicial inclusion `spanSSet ⟶ squareSSet`. -/
noncomputable def spanToSquare : spanSSet.{u} ⟶ squareSSet.{u} :=
  posetNerveMap.{u} ⟨Subtype.val, fun _ _ h => h⟩

/-- Simplicial inclusion `cospanSSet ⟶ squareSSet`. -/
noncomputable def cospanToSquare : cospanSSet.{u} ⟶ squareSSet.{u} :=
  posetNerveMap.{u} ⟨Subtype.val, fun _ _ h => h⟩

/-- The simplicial join `Λ²₀ ⋆ Δ[n]`, modeled as the nerve of `SpanPoset ⊕ₗ Fin (n + 1)`. -/
noncomputable abbrev spanJoinSSet (n : ℕ) : SSet.{u} :=
  posetNerve.{u} (SpanPoset ⊕ₗ Fin (n + 1))

/-- The boundary subcomplex `Λ²₀ ⋆ ∂Δ[n]` inside `Λ²₀ ⋆ Δ[n]`. -/
noncomputable def spanJoinBoundary (n : ℕ) : (spanJoinSSet.{u} n).Subcomplex where
  obj m := {s | ∃ i : Fin (n + 1),
    ∀ k : Fin (m.unop.len + 1), s.obj k ≠ ULift.up (toLex (Sum.inr i))}
  map f _ hs :=
    Exists.elim hs (fun i hi => ⟨i, fun k => hi (f.unop.toOrderHom k)⟩)

/-- Underlying map of `Λ²₀ ⋆ {0} ↪ Λ²₀ ⋆ Δ[n]`. -/
def squareToSpanJoinFun (n : ℕ) (p : SquarePoset) : SpanPoset ⊕ₗ Fin (n + 1) :=
  if h : p = (1, 1) then toLex (Sum.inr 0) else toLex (Sum.inl ⟨p, h⟩)

/-- Inclusion `Λ²₀ ⋆ {0} ↪ Λ²₀ ⋆ Δ[n]` identifying a square with the `0`-th cocone. -/
def squareToSpanJoinOrderHom (n : ℕ) : SquarePoset →o SpanPoset ⊕ₗ Fin (n + 1) where
  toFun := squareToSpanJoinFun n
  monotone' p q hpq :=
    dite (p = (1, 1))
      (fun hp =>
        have hq : q = (1, 1) :=
          Prod.ext (le_antisymm (Fin.le_last _) (hp ▸ hpq).1)
            (le_antisymm (Fin.le_last _) (hp ▸ hpq).2)
        have ep : squareToSpanJoinFun n p = toLex (Sum.inr 0) := dif_pos hp
        have eq : squareToSpanJoinFun n q = toLex (Sum.inr 0) := dif_pos hq
        ep.symm ▸ eq.symm ▸ Sum.Lex.inr le_rfl)
      (fun hp =>
        have ep : squareToSpanJoinFun n p = toLex (Sum.inl ⟨p, hp⟩) := dif_neg hp
        dite (q = (1, 1))
          (fun hq =>
            have eq : squareToSpanJoinFun n q = toLex (Sum.inr 0) := dif_pos hq
            ep.symm ▸ eq.symm ▸ Sum.Lex.sep _ _)
          (fun hq =>
            have eq : squareToSpanJoinFun n q = toLex (Sum.inl ⟨q, hq⟩) := dif_neg hq
            ep.symm ▸ eq.symm ▸ Sum.Lex.inl hpq))

/-- Simplicial inclusion `squareSSet ⟶ spanJoinSSet n` at vertex `0`. -/
noncomputable def squareToSpanJoin (n : ℕ) : squareSSet.{u} ⟶ spanJoinSSet.{u} n :=
  posetNerveMap.{u} (squareToSpanJoinOrderHom n)

/-- The simplicial join `Δ[n] ⋆ Λ²₂`, modeled as the nerve of `Fin (n + 1) ⊕ₗ CospanPoset`. -/
noncomputable abbrev cospanJoinSSet (n : ℕ) : SSet.{u} :=
  posetNerve.{u} (Fin (n + 1) ⊕ₗ CospanPoset)

/-- The boundary subcomplex `∂Δ[n] ⋆ Λ²₂` inside `Δ[n] ⋆ Λ²₂`. -/
noncomputable def cospanJoinBoundary (n : ℕ) : (cospanJoinSSet.{u} n).Subcomplex where
  obj m := {s | ∃ i : Fin (n + 1),
    ∀ k : Fin (m.unop.len + 1), s.obj k ≠ ULift.up (toLex (Sum.inl i))}
  map f _ hs :=
    Exists.elim hs (fun i hi => ⟨i, fun k => hi (f.unop.toOrderHom k)⟩)

/-- Underlying map of `{n} ⋆ Λ²₂ ↪ Δ[n] ⋆ Λ²₂`. -/
def squareToCospanJoinFun (n : ℕ) (p : SquarePoset) : Fin (n + 1) ⊕ₗ CospanPoset :=
  if h : p = (0, 0) then toLex (Sum.inl (Fin.last n)) else toLex (Sum.inr ⟨p, h⟩)

/-- Inclusion `{n} ⋆ Λ²₂ ↪ Δ[n] ⋆ Λ²₂` identifying a square with the final cone. -/
def squareToCospanJoinOrderHom (n : ℕ) : SquarePoset →o Fin (n + 1) ⊕ₗ CospanPoset where
  toFun := squareToCospanJoinFun n
  monotone' p q hpq :=
    dite (q = (0, 0))
      (fun hq =>
        have hp : p = (0, 0) :=
          Prod.ext (le_antisymm (hq ▸ hpq).1 (Fin.zero_le _))
            (le_antisymm (hq ▸ hpq).2 (Fin.zero_le _))
        have ep : squareToCospanJoinFun n p = toLex (Sum.inl (Fin.last n)) := dif_pos hp
        have eq : squareToCospanJoinFun n q = toLex (Sum.inl (Fin.last n)) := dif_pos hq
        ep.symm ▸ eq.symm ▸ Sum.Lex.inl le_rfl)
      (fun hq =>
        have eq : squareToCospanJoinFun n q = toLex (Sum.inr ⟨q, hq⟩) := dif_neg hq
        dite (p = (0, 0))
          (fun hp =>
            have ep : squareToCospanJoinFun n p = toLex (Sum.inl (Fin.last n)) := dif_pos hp
            ep.symm ▸ eq.symm ▸ Sum.Lex.sep _ _)
          (fun hp =>
            have ep : squareToCospanJoinFun n p = toLex (Sum.inr ⟨p, hp⟩) := dif_neg hp
            ep.symm ▸ eq.symm ▸ Sum.Lex.inr hpq))

/-- Simplicial inclusion `squareSSet ⟶ cospanJoinSSet n` at the last vertex `n`. -/
noncomputable def squareToCospanJoin (n : ℕ) : squareSSet.{u} ⟶ cospanJoinSSet.{u} n :=
  posetNerveMap.{u} (squareToCospanJoinOrderHom n)

/-- Vertex of `posetNerve P` associated to `p : P`, as a morphism from `Δ[0]`. -/
noncomputable def posetVertex {P : Type} [Preorder P] (p : P) :
    (Δ[0] : SSet.{u}) ⟶ posetNerve.{u} P :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (ULift.up p))

/-- Evaluation of `f : posetNerve P ⟶ C` on an element `p : P`. -/
noncomputable def evalVertex {P : Type} [Preorder P] {C : SSet.{u}}
    (f : posetNerve.{u} P ⟶ C) (p : P) : C _⦋0⦌ :=
  f.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up p))

/-- Evaluation of `f : posetNerve P ⟶ C` on a comparable pair `p ≤ q`. -/
noncomputable def evalEdge {P : Type} [Preorder P] {C : SSet.{u}}
    (f : posetNerve.{u} P ⟶ C) {p q : P} (h : p ≤ q) : C _⦋1⦌ :=
  f.app (Opposite.op ⦋1⦌)
    (@ComposableArrows.mk₁ (ULift.{u} P) _ (ULift.up p) (ULift.up q) (homOfLE h))

/-- Top edge `(0, 0) → (0, 1)` of a square. -/
noncomputable def topEdge {C : SSet.{u}} (σ : squareSSet.{u} ⟶ C) : C _⦋1⦌ :=
  evalEdge σ (p := (0, 0)) (q := (0, 1)) ⟨le_rfl, Fin.zero_le _⟩

/-- Bottom edge `(1, 0) → (1, 1)` of a square. -/
noncomputable def bottomEdge {C : SSet.{u}} (σ : squareSSet.{u} ⟶ C) : C _⦋1⦌ :=
  evalEdge σ (p := (1, 0)) (q := (1, 1)) ⟨le_rfl, Fin.zero_le _⟩

/-- Left edge `(0, 0) → (1, 0)` of a square. -/
noncomputable def leftEdge {C : SSet.{u}} (σ : squareSSet.{u} ⟶ C) : C _⦋1⦌ :=
  evalEdge σ (p := (0, 0)) (q := (1, 0)) ⟨Fin.zero_le _, le_rfl⟩

/-- Right edge `(0, 1) → (1, 1)` of a square. -/
noncomputable def rightEdge {C : SSet.{u}} (σ : squareSSet.{u} ⟶ C) : C _⦋1⦌ :=
  evalEdge σ (p := (0, 1)) (q := (1, 1)) ⟨Fin.zero_le _, le_rfl⟩

/-- Horizontal edge `(0, 0) → (0, 1)` of a span diagram. -/
noncomputable def spanTopEdge {C : SSet.{u}} (p : spanSSet.{u} ⟶ C) : C _⦋1⦌ :=
  evalEdge p
    (p := ⟨(0, 0), fun h => Fin.zero_ne_one (congrArg Prod.fst h)⟩)
    (q := ⟨(0, 1), fun h => Fin.zero_ne_one (congrArg Prod.fst h)⟩)
    ⟨le_rfl, Fin.zero_le _⟩

/-- Right vertical edge `(0, 1) → (1, 1)` of a cospan diagram. -/
noncomputable def cospanRightEdge {C : SSet.{u}} (q : cospanSSet.{u} ⟶ C) : C _⦋1⦌ :=
  evalEdge q
    (p := ⟨(0, 1), fun h => Fin.zero_ne_one (congrArg Prod.snd h).symm⟩)
    (q := ⟨(1, 1), fun h => Fin.zero_ne_one (congrArg Prod.fst h).symm⟩)
    ⟨Fin.zero_le _, le_rfl⟩

/-- A 0-simplex `x` of an `∞`-category `C` is initial if every boundary `∂Δ[n + 1] ⟶ C`
sending vertex `0` to `x` extends to `Δ[n + 1] ⟶ C` (Lurie, *HTT*, Prop. 1.2.12.4). -/
def IsInitialObject (C : SSet.{u}) (x : C _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (α : (∂Δ[n + 1] : SSet.{u}) ⟶ C),
    (∀ v : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}),
      v ≫ (∂Δ[n + 1]).ι = SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) →
      SSet.yonedaEquiv (v ≫ α) = x) →
    ∃ β : (Δ[n + 1] : SSet.{u}) ⟶ C, (∂Δ[n + 1]).ι ≫ β = α

/-- A 0-simplex `x` of an `∞`-category `C` is terminal if every boundary `∂Δ[n + 1] ⟶ C`
sending the final vertex `n + 1` to `x` extends to `Δ[n + 1] ⟶ C`. -/
def IsTerminalObject (C : SSet.{u}) (x : C _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (α : (∂Δ[n + 1] : SSet.{u}) ⟶ C),
    (∀ v : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}),
      v ≫ (∂Δ[n + 1]).ι =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) →
      SSet.yonedaEquiv (v ≫ α) = x) →
    ∃ β : (Δ[n + 1] : SSet.{u}) ⟶ C, (∂Δ[n + 1]).ι ≫ β = α

/-- A zero object in an `∞`-category is an object that is both initial and terminal. -/
def IsZeroObject (C : SSet.{u}) (x : C _⦋0⦌) : Prop :=
  IsInitialObject C x ∧ IsTerminalObject C x

/-- An `∞`-category is pointed if it admits a zero object. -/
def IsPointed (C : SSet.{u}) : Prop :=
  ∃ z : C _⦋0⦌, IsZeroObject C z

/-- A square `σ` in `C` is a homotopy pushout (coCartesian) square if it is an initial object
of the under-`∞`-category `C_{p/}` of its underlying span `p` (Lurie, *HTT*, §1.2.13, §4.4.2). -/
def IsPushoutSquare (C : SSet.{u}) (σ : squareSSet.{u} ⟶ C) : Prop :=
  ∀ (n : ℕ) (α : (spanJoinBoundary.{u} (n + 1) : SSet.{u}) ⟶ C),
    (∀ ι₀ : squareSSet.{u} ⟶ (spanJoinBoundary.{u} (n + 1) : SSet.{u}),
      ι₀ ≫ (spanJoinBoundary.{u} (n + 1)).ι = squareToSpanJoin.{u} (n + 1) →
      ι₀ ≫ α = σ) →
    ∃ β : spanJoinSSet.{u} (n + 1) ⟶ C, (spanJoinBoundary.{u} (n + 1)).ι ≫ β = α

/-- A square `σ` in `C` is a homotopy pullback (Cartesian) square if it is a terminal object
of the over-`∞`-category `C_{/q}` of its underlying cospan `q` (Lurie, *HTT*, §1.2.13, §4.4.2). -/
def IsPullbackSquare (C : SSet.{u}) (σ : squareSSet.{u} ⟶ C) : Prop :=
  ∀ (n : ℕ) (α : (cospanJoinBoundary.{u} (n + 1) : SSet.{u}) ⟶ C),
    (∀ ι₁ : squareSSet.{u} ⟶ (cospanJoinBoundary.{u} (n + 1) : SSet.{u}),
      ι₁ ≫ (cospanJoinBoundary.{u} (n + 1)).ι = squareToCospanJoin.{u} (n + 1) →
      ι₁ ≫ α = σ) →
    ∃ β : cospanJoinSSet.{u} (n + 1) ⟶ C, (cospanJoinBoundary.{u} (n + 1)).ι ≫ β = α

/-- A subcomplex `S` of an `∞`-category `C` is a subcategory in the sense of Lurie (*HTT*,
§1.2.11) if it is the pullback along `C ⟶ N(hC)` of the nerve of a subcategory of `hC`. -/
def IsSubcategory (C : SSet.{u}) (S : C.Subcomplex) : Prop :=
  ∃ (P₀ : Set (hoFunctor.obj C))
    (P₁ : MorphismProperty (hoFunctor.obj C)),
    (∀ ⦃x : hoFunctor.obj C⦄, x ∈ P₀ → P₁ (𝟙 x)) ∧
    (∀ ⦃x y z : hoFunctor.obj C⦄ ⦃f : x ⟶ y⦄ ⦃g : y ⟶ z⦄,
      P₁ f → P₁ g → P₁ (f ≫ g)) ∧
    (∀ ⦃x y : hoFunctor.obj C⦄ ⦃f : x ⟶ y⦄, P₁ f → x ∈ P₀ ∧ y ∈ P₀) ∧
    ∀ (m : SimplexCategoryᵒᵖ) (s : C.obj m),
      s ∈ S.obj m ↔
        (∀ i : Fin (m.unop.len + 1),
          ((nerveAdjunction.unit.app C).app m s).obj i ∈ P₀) ∧
        (∀ ⦃i j : Fin (m.unop.len + 1)⦄ (h : i ≤ j),
          P₁ (((nerveAdjunction.unit.app C).app m s).map (homOfLE h)))

/-- A 1-simplex `e` of an `∞`-category `C` is an equivalence if its image in the homotopy
category `hC` is an isomorphism. -/
def IsEquivalence (C : SSet.{u}) (e : C _⦋1⦌) : Prop :=
  IsIso (((nerveAdjunction.unit.app C).app (Opposite.op ⦋1⦌) e).hom)

/-- An exact `∞`-category `(C, M, E)` in the sense of Dyckerhoff and Kapranov,
*Higher Segal Spaces* (`arXiv:1212.3563`, Definition 7.2.1, p. 116); morphisms in `M` are
cofibrations and morphisms in `E` are fibrations. -/
structure IsExactInftyCategory (C : SSet.{u}) [C.Quasicategory]
    (M E : C.Subcomplex) : Prop where
  pointed : IsPointed C
  subM : IsSubcategory C M
  subE : IsSubcategory C E
  memM_obj : ∀ x : C _⦋0⦌, x ∈ M.obj (Opposite.op ⦋0⦌)
  memE_obj : ∀ x : C _⦋0⦌, x ∈ E.obj (Opposite.op ⦋0⦌)
  memM_equiv : ∀ e : C _⦋1⦌, IsEquivalence C e → e ∈ M.obj (Opposite.op ⦋1⦌)
  memE_equiv : ∀ e : C _⦋1⦌, IsEquivalence C e → e ∈ E.obj (Opposite.op ⦋1⦌)
  pushout_exists : ∀ p : spanSSet.{u} ⟶ C,
    spanTopEdge p ∈ M.obj (Opposite.op ⦋1⦌) →
    ∃ σ : squareSSet.{u} ⟶ C, spanToSquare ≫ σ = p ∧ IsPushoutSquare C σ
  pushout_memM : ∀ σ : squareSSet.{u} ⟶ C,
    topEdge σ ∈ M.obj (Opposite.op ⦋1⦌) → IsPushoutSquare C σ →
    bottomEdge σ ∈ M.obj (Opposite.op ⦋1⦌)
  pullback_exists : ∀ q : cospanSSet.{u} ⟶ C,
    cospanRightEdge q ∈ E.obj (Opposite.op ⦋1⦌) →
    ∃ σ : squareSSet.{u} ⟶ C, cospanToSquare ≫ σ = q ∧ IsPullbackSquare C σ
  pullback_memE : ∀ σ : squareSSet.{u} ⟶ C,
    rightEdge σ ∈ E.obj (Opposite.op ⦋1⦌) → IsPullbackSquare C σ →
    leftEdge σ ∈ E.obj (Opposite.op ⦋1⦌)
  cocart_to_cart : ∀ σ : squareSSet.{u} ⟶ C,
    IsZeroObject C (evalVertex σ (1, 0)) →
    topEdge σ ∈ M.obj (Opposite.op ⦋1⦌) → IsPushoutSquare C σ →
    rightEdge σ ∈ E.obj (Opposite.op ⦋1⦌) ∧ IsPullbackSquare C σ
  cart_to_cocart : ∀ σ : squareSSet.{u} ⟶ C,
    IsZeroObject C (evalVertex σ (1, 0)) →
    rightEdge σ ∈ E.obj (Opposite.op ⦋1⦌) → IsPullbackSquare C σ →
    topEdge σ ∈ M.obj (Opposite.op ⦋1⦌) ∧ IsPushoutSquare C σ

/-- Inclusion `X ⟶ Δ[1] ⨯ X` at endpoint `ε : Fin 2`. -/
noncomputable def endpointIncl (X : SSet.{u}) (ε : Fin 2) :
    X ⟶ (Δ[1] : SSet.{u}) ⨯ X :=
  prod.lift
    (SSet.stdSimplex.isTerminalObj₀.from X ≫
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ε))
    (𝟙 X)

/-- Component 1-simplex `F(p) : C _⦋1⦌` of a morphism of diagrams `F : Δ[1] ⨯ posetNerve P ⟶ C`
at a vertex `p : P`. -/
noncomputable def componentEdge {P : Type} [Preorder P] {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⨯ posetNerve.{u} P ⟶ C) (p : P) : C _⦋1⦌ :=
  SSet.yonedaEquiv
    (prod.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
        posetVertex.{u} p) ≫ F)

/-- `F : Δ[1] ⨯ spanSSet ⟶ C` is a morphism of span diagrams from `p₀` to `p₁`. -/
def IsSpanMorphism {C : SSet.{u}} (p₀ p₁ : spanSSet.{u} ⟶ C)
    (F : (Δ[1] : SSet.{u}) ⨯ spanSSet.{u} ⟶ C) : Prop :=
  endpointIncl spanSSet.{u} 0 ≫ F = p₀ ∧ endpointIncl spanSSet.{u} 1 ≫ F = p₁

/-- `F : Δ[1] ⨯ spanSSet ⟶ C` is a cofibration between span diagrams (pointwise in `M`). -/
def IsSpanCofibration {C : SSet.{u}} (M : C.Subcomplex)
    (F : (Δ[1] : SSet.{u}) ⨯ spanSSet.{u} ⟶ C) : Prop :=
  ∀ v : SpanPoset, componentEdge F v ∈ M.obj (Opposite.op ⦋1⦌)

/-- `Φ : Δ[1] ⨯ squareSSet ⟶ C` is a morphism from the pushout square `σ₀` to `σ₁` extending
the span morphism `F`, witnessing `componentEdge Φ (1, 1)` as an induced map on pushouts. -/
def ExtendsToPushouts {C : SSet.{u}} (σ₀ σ₁ : squareSSet.{u} ⟶ C)
    (F : (Δ[1] : SSet.{u}) ⨯ spanSSet.{u} ⟶ C)
    (Φ : (Δ[1] : SSet.{u}) ⨯ squareSSet.{u} ⟶ C) : Prop :=
  endpointIncl squareSSet.{u} 0 ≫ Φ = σ₀ ∧
  endpointIncl squareSSet.{u} 1 ≫ Φ = σ₁ ∧
  prod.map (𝟙 (Δ[1] : SSet.{u})) spanToSquare.{u} ≫ Φ = F

theorem main :
    ∀ (C : SSet.{u}) [C.Quasicategory] (M E : C.Subcomplex),
      IsExactInftyCategory C M E →
      ∀ (p₀ p₁ : spanSSet.{u} ⟶ C) (σ₀ σ₁ : squareSSet.{u} ⟶ C),
        spanToSquare.{u} ≫ σ₀ = p₀ →
        spanToSquare.{u} ≫ σ₁ = p₁ →
        IsPushoutSquare C σ₀ →
        IsPushoutSquare C σ₁ →
        ∀ (F : (Δ[1] : SSet.{u}) ⨯ spanSSet.{u} ⟶ C),
          IsSpanMorphism p₀ p₁ F →
          IsSpanCofibration M F →
          ∀ (Φ : (Δ[1] : SSet.{u}) ⨯ squareSSet.{u} ⟶ C),
            ExtendsToPushouts σ₀ σ₁ F Φ →
            componentEdge Φ (1, 1) ∈ M.obj (Opposite.op ⦋1⦌) := by
  sorry

end OMA.S_mo_481228
