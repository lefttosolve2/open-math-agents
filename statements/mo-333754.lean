import Mathlib

/-!
# Straightening of a marked simplicial set

Source: https://mathoverflow.net/questions/333754

Let `X` be a simplicial set and let `φ = id : ℭ[X] → ℭ[X]` be the identity functor on its
simplicial rigidification (the left adjoint to the homotopy coherent nerve `SimplicialNerve`,
Lurie, *Higher Topos Theory* (HTT) §1.1.5). The question asks whether, assuming `X` is a
quasicategory, all edges of the marked simplicial sets `St_φ^+(X^♯)(x)` are marked for every
vertex `x ∈ ℭ[X]_0` (HTT §3.2.1), noting in particular the case `X = Δ^2` and
`St_φ^+((Δ^2)^♯)(2) ≅ (Δ^1)^2`.

Conventions (following Lurie HTT §1.1.5, §2.2.1, §3.1.1, §3.2.1):
- Simplicial sets are `SSet.{0}`; quasicategories are Mathlib's `SSet.Quasicategory`.
- Simplicial categories are `CategoryTheory.SimplicialCategory` (`EnrichedOrdinaryCategory SSet`),
  with homotopy coherent nerve `CategoryTheory.SimplicialNerve` and simplex thickenings
  `CategoryTheory.SimplicialThickening` (HTT §1.1.5).
- A marked simplicial set (`MarkedSSet`) is a simplicial set `base` together with a set `marked`
  of 1-simplices containing all degenerate 1-simplices; `X^♯` marks every 1-simplex, and `IsSharp`
  asserts that every 1-simplex is marked.
- `(Set_Δ^+)^C` (`MarkedSimplicialFunctor C`) is the category of simplicial functors from `C` to
  `Set_Δ^+` enriched via `Map^♯` (HTT §3.1.4, §3.2.1): every 1-simplex of `sHom c d` sends marked
  edges of `F(c)` to marked edges of `F(d)`.
- The rigidification `ℭ[X]` is characterized by its universal property as the left adjoint to
  `SimplicialNerve`: a simplicial category `C` with a unit map `η : X ⟶ SimplicialNerve C`
  (corresponding to `φ = id : ℭ[X] → ℭ[X]`) satisfying `IsRigidification X C η`.
- Marked straightening `St_φ^+(Y)` (coCartesian / left-cone convention matching
  `St_φ^+((Δ^2)^♯)(2) ≅ (Δ^1)^2`) is characterized by its universal property as the left adjoint
  to marked unstraightening `Un_φ^+` (HTT §3.2.1.2): a `MarkedSimplicialFunctor C` equipped with
  a universal morphism `u : UnPlusHom C φ Y St`.
-/

namespace OMA.S_mo_333754

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory

/-- A marked simplicial set: a simplicial set together with a set of marked 1-simplices containing
all degenerate 1-simplices (HTT Definition 3.1.0.1). -/
structure MarkedSSet where
  /-- The underlying simplicial set. -/
  base : SSet.{0}
  /-- The set of marked 1-simplices. -/
  marked : Set (base _⦋1⦌)
  /-- Every degenerate 1-simplex is marked. -/
  degen_mem : ∀ x : base _⦋0⦌, base.σ 0 x ∈ marked

/-- The maximally marked simplicial set `X^♯`, in which every 1-simplex is marked. -/
def MarkedSSet.sharp (X : SSet.{0}) : MarkedSSet where
  base := X
  marked := Set.univ
  degen_mem _ := trivial

/-- Predicate asserting that every 1-simplex of a marked simplicial set is marked. -/
def MarkedSSet.IsSharp (M : MarkedSSet) : Prop :=
  ∀ e : M.base _⦋1⦌, e ∈ M.marked

/-- A marked simplicial set equipped with a projection map to a base simplicial set `S`. -/
structure MarkedSSetOver (S : SSet.{0}) extends MarkedSSet where
  /-- Structure morphism to the base simplicial set `S`. -/
  proj : base ⟶ S

/-- The maximally marked simplicial set `X^♯` regarded as an object over `X` via `𝟙 X`. -/
def MarkedSSetOver.sharpSelf (X : SSet.{0}) : MarkedSSetOver X where
  toMarkedSSet := MarkedSSet.sharp X
  proj := 𝟙 X

/-- A simplicial functor `C → (Set_Δ^+, Map^♯)` (HTT §3.1.4, §3.2.1): a family of marked
simplicial sets with a compatible right action of `sHom c d` such that every 1-simplex of
`sHom c d` sends marked edges of `obj c` to marked edges of `obj d`. -/
structure MarkedSimplicialFunctor (C : Type) [Category.{0} C] [SimplicialCategory C] where
  /-- Marked simplicial set assigned to each object of `C`. -/
  obj : C → MarkedSSet
  /-- Enriched functoriality action `(obj c).base ⊗ sHom c d ⟶ (obj d).base`. -/
  act : ∀ {c d : C}, (obj c).base ⊗ sHom c d ⟶ (obj d).base
  /-- `Map^♯`-enrichment: every 1-simplex of `sHom c d` preserves marked edges. -/
  act_marked : ∀ {c d : C} (e : (obj c).base _⦋1⦌) (γ : (sHom c d) _⦋1⦌),
    e ∈ (obj c).marked → act.app (Opposite.op ⦋1⦌) (e, γ) ∈ (obj d).marked
  /-- Identity axiom for the simplicial action. -/
  act_id : ∀ (c : C),
    (ρ_ (obj c).base).inv ≫ ((obj c).base ◁ eId SSet c) ≫ act = 𝟙 (obj c).base
  /-- Associativity axiom for the simplicial action. -/
  act_comp : ∀ (c d e : C),
    (α_ (obj c).base (sHom c d) (sHom d e)).hom ≫
      ((obj c).base ◁ sHomComp c d e) ≫ act =
      (act ▷ sHom d e) ≫ act

/-- A morphism (marked simplicial natural transformation) between marked simplicial functors. -/
structure MarkedNatTrans {C : Type} [Category.{0} C] [SimplicialCategory C]
    (F G : MarkedSimplicialFunctor C) where
  /-- Component morphism of underlying simplicial sets at each object of `C`. -/
  app : ∀ c : C, (F.obj c).base ⟶ (G.obj c).base
  /-- Each component preserves marked edges. -/
  app_marked : ∀ (c : C) (e : (F.obj c).base _⦋1⦌),
    e ∈ (F.obj c).marked → (app c).app (Opposite.op ⦋1⦌) e ∈ (G.obj c).marked
  /-- Compatibility with the simplicial action of `C`. -/
  naturality : ∀ {c d : C},
    F.act ≫ app d = (app c ▷ sHom c d) ≫ G.act

/-- Functoriality of `SimplicialNerve` on enriched functors `C → D`. -/
def simplicialNerveMap {C D : Type} [Category.{0} C] [SimplicialCategory C]
    [Category.{0} D] [SimplicialCategory D] (G : EnrichedFunctor SSet C D) :
    SimplicialNerve C ⟶ SimplicialNerve D where
  app _ := ↾(fun H => H.comp SSet G)
  naturality _ _ _ :=
    ConcreteCategory.ext (TypeCat.Fun.ext (funext (fun _ =>
      EnrichedFunctor.ext _ (fun _ => rfl) (fun _ _ =>
        Eq.trans (Category.comp_id _) (Category.assoc _ _ _)))))

/-- Universal property of the simplicial rigidification `ℭ[X]` (left adjoint to `SimplicialNerve`,
HTT §1.1.5): `(C, η)` represents morphisms from `X` into homotopy coherent nerves. -/
def IsRigidification (X : SSet.{0}) (C : Type) [Category.{0} C] [SimplicialCategory C]
    (η : X ⟶ SimplicialNerve C) : Prop :=
  ∀ (D : Type) [Category.{0} D] [SimplicialCategory D],
    Function.Bijective (fun G : EnrichedFunctor SSet C D => η ≫ simplicialNerveMap G)

/-- The linearly ordered set of vertices of the left cone `(Δ^n)^◁ = {⊥} ⋆ [n]`. -/
abbrev ConePoset (n : ℕ) := WithBot (ULift.{0} (Fin (n + 1)))

/-- The cone point `⊥` in `ℭ[(Δ^n)^◁]`. -/
def coneVert (n : ℕ) : SimplicialThickening (ConePoset n) :=
  SimplicialThickening.mk ⊥

/-- The vertex `i` of `Δ^n` embedded in `ℭ[(Δ^n)^◁]`. -/
def coneObj {n : ℕ} (i : ULift.{0} (Fin (n + 1))) : SimplicialThickening (ConePoset n) :=
  SimplicialThickening.mk (WithBot.some i)

/-- The order-preserving inclusion `[n] → (Δ^n)^◁`. -/
def coneIncl (n : ℕ) : ULift.{0} (Fin (n + 1)) →o ConePoset n where
  toFun := WithBot.some
  monotone' _ _ h := WithBot.coe_le_coe.mpr h

/-- Functoriality of the left cone `(Δ^m)^◁ → (Δ^n)^◁` induced by `f : ⦋m⦌ ⟶ ⦋n⦌`. -/
def withBotMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : ConePoset m →o ConePoset n where
  toFun := Option.map f.toOrderHom.uliftMap
  monotone' a b h :=
    match a, b, h with
    | none, _, _ => bot_le
    | some _, some _, h =>
      WithBot.coe_le_coe.mpr (f.toOrderHom.uliftMap.monotone (WithBot.coe_le_coe.mp h))

/-- The mapping simplicial set `Map_{ℭ[(Δ^n)^◁]}(⊥, i)`. -/
def coneHom (n : ℕ) (i : ULift.{0} (Fin (n + 1))) : SSet.{0} :=
  sHom (coneVert n) (coneObj i)

/-- The induced map `Map_{ℭ[(Δ^m)^◁]}(⊥, i) ⟶ Map_{ℭ[(Δ^n)^◁]}(⊥, f(i))`. -/
def coneHomMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : ULift.{0} (Fin (m + 1))) :
    coneHom m i ⟶ coneHom n (f.toOrderHom.uliftMap i) :=
  (SimplicialThickening.functor (withBotMap f)).map (coneVert m) (coneObj i)

/-- The right action of `Map_{ℭ[Δ^n]}(i, j)` on `Map_{ℭ[(Δ^n)^◁]}(⊥, i)` in `ℭ[(Δ^n)^◁]`. -/
def coneAct (n : ℕ) (i j : ULift.{0} (Fin (n + 1))) :
    coneHom n i ⊗ sHom (SimplicialThickening.mk i) (SimplicialThickening.mk j) ⟶ coneHom n j :=
  (𝟙 (coneHom n i) ⊗ₘ (SimplicialThickening.functor (coneIncl n)).map ⟨i⟩ ⟨j⟩) ≫
    sHomComp (coneVert n) (coneObj i) (coneObj j)

/-- The path `{⊥, 1}` in `ℭ[(Δ^1)^◁]`. -/
def canonicalPath₀ :
    SimplicialThickening.Path (⊥ : ConePoset 1) (WithBot.some (ULift.up (1 : Fin 2))) where
  I := {(⊥ : ConePoset 1), WithBot.some (ULift.up (1 : Fin 2))}
  left := Or.inl rfl
  right := Or.inr rfl
  left_le _ _ := bot_le
  le_right _ h := Or.elim h (fun h1 => h1.symm ▸ bot_le) (fun h2 => h2.symm ▸ le_rfl)

/-- The path `{⊥, 0, 1}` in `ℭ[(Δ^1)^◁]`. -/
def canonicalPath₁ :
    SimplicialThickening.Path (⊥ : ConePoset 1) (WithBot.some (ULift.up (1 : Fin 2))) where
  I := {(⊥ : ConePoset 1), WithBot.some (ULift.up (0 : Fin 2)), WithBot.some (ULift.up (1 : Fin 2))}
  left := Or.inl rfl
  right := Or.inr (Or.inr rfl)
  left_le _ _ := bot_le
  le_right _ h :=
    Or.elim h (fun h1 => h1.symm ▸ bot_le)
      (fun h2 => Or.elim h2
        (fun h3 => h3.symm ▸ WithBot.coe_le_coe.mpr (Fin.zero_le (1 : Fin 2)))
        (fun h4 => h4.symm ▸ le_rfl))

/-- The canonical 1-simplex `{⊥, 1} ⊆ {⊥, 0, 1}` of `Map_{ℭ[(Δ^1)^◁]}(⊥, 1)` determining marked
edges of `Un_φ^+(F)` (HTT §3.2.1.2). -/
def canonicalEdge : (coneHom 1 ⟨1⟩) _⦋1⦌ :=
  ComposableArrows.mk₁
    (⟨⟨⟨fun _ h => Or.elim h Or.inl (fun h2 => Or.inr (Or.inr h2))⟩⟩⟩ :
      (canonicalPath₀ : coneVert 1 ⟶ coneObj ⟨1⟩) ⟶ canonicalPath₁)

/-- A morphism in `(Set_Δ^+)_{/S}` from `Y` into the marked unstraightening `Un_φ^+(F)`
(Lurie HTT §3.2.1.2). -/
structure UnPlusHom {S : SSet.{0}} (C : Type) [Category.{0} C] [SimplicialCategory C]
    (φ : S ⟶ SimplicialNerve C) (Y : MarkedSSetOver S)
    (F : MarkedSimplicialFunctor C) where
  /-- Component simplicial maps `Map_{ℭ[(Δ^n)^◁]}(⊥, i) ⟶ F(φ_n(p(y))(i))`. -/
  comp : ∀ (n : ℕ) (y : Y.base _⦋n⦌) (i : ULift.{0} (Fin (n + 1))),
    coneHom n i ⟶ (F.obj ((φ.app (Opposite.op ⦋n⦌) (Y.proj.app (Opposite.op ⦋n⦌) y)).obj ⟨i⟩)).base
  /-- Compatibility with the simplicial action of `ℭ[Δ^n]`. -/
  act_compat : ∀ (n : ℕ) (y : Y.base _⦋n⦌) (i j : ULift.{0} (Fin (n + 1))),
    coneAct n i j ≫ comp n y j =
      (comp n y i ⊗ₘ (φ.app (Opposite.op ⦋n⦌) (Y.proj.app (Opposite.op ⦋n⦌) y)).map ⟨i⟩ ⟨j⟩) ≫
        F.act
  /-- Simplicial naturality in `⦋m⦌ ⟶ ⦋n⦌`. -/
  naturality : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (y : Y.base _⦋n⦌) (i : ULift.{0} (Fin (m + 1)))
    (k : SimplexCategoryᵒᵖ) (x : (coneHom m i).obj k),
    HEq ((comp m (Y.base.map f.op y) i).app k x)
      ((coneHomMap f i ≫ comp n y (f.toOrderHom.uliftMap i)).app k x)
  /-- Marked edges of `Y` map `canonicalEdge` to marked edges of `F`. -/
  marked_compat : ∀ (e : Y.base _⦋1⦌), e ∈ Y.marked →
    (comp 1 e ⟨1⟩).app (Opposite.op ⦋1⦌) canonicalEdge ∈
      (F.obj ((φ.app (Opposite.op ⦋1⦌) (Y.proj.app (Opposite.op ⦋1⦌) e)).obj ⟨⟨1⟩⟩)).marked

/-- Postcomposition of `u : Y ⟶ Un_φ^+(F)` with `Un_φ^+(τ)` for `τ : F ⟶ G`. -/
def UnPlusHom.postcomp {S : SSet.{0}} {C : Type} [Category.{0} C] [SimplicialCategory C]
    {φ : S ⟶ SimplicialNerve C} {Y : MarkedSSetOver S}
    {F G : MarkedSimplicialFunctor C}
    (u : UnPlusHom C φ Y F) (τ : MarkedNatTrans F G) : UnPlusHom C φ Y G where
  comp n y i := u.comp n y i ≫ τ.app _
  act_compat n y i j :=
    Eq.trans (Category.assoc _ _ _).symm
      (Eq.trans (congrArg (· ≫ τ.app _) (u.act_compat n y i j))
        (Eq.trans (Category.assoc _ _ _)
          (Eq.trans (congrArg (_ ≫ ·) τ.naturality)
            (Eq.trans (Category.assoc _ _ _).symm
              (congrArg (· ≫ G.act)
                (MonoidalCategory.tensorHom_comp_whiskerRight _ _ _))))))
  naturality {m n} f y i k x :=
    @Eq.rec ((SimplicialNerve C) _⦋m⦌)
      ((SimplicialNerve C).map f.op (φ.app (Opposite.op ⦋n⦌) (Y.proj.app (Opposite.op ⦋n⦌) y)))
      (fun ψ _ =>
        ∀ (a : (F.obj (ψ.obj ⟨i⟩)).base.obj k),
          HEq a ((coneHomMap f i ≫ u.comp n y (f.toOrderHom.uliftMap i)).app k x) →
          HEq ((τ.app (ψ.obj ⟨i⟩)).app k a)
            ((τ.app ((φ.app (Opposite.op ⦋n⦌) (Y.proj.app (Opposite.op ⦋n⦌) y)).obj
              ⟨f.toOrderHom.uliftMap i⟩)).app k
              ((coneHomMap f i ≫ u.comp n y (f.toOrderHom.uliftMap i)).app k x)))
      (fun _ ha => heq_of_eq (congrArg ((τ.app _).app k) (eq_of_heq ha)))
      (φ.app (Opposite.op ⦋m⦌) (Y.proj.app (Opposite.op ⦋m⦌) (Y.base.map f.op y)))
      (Eq.trans
        (ConcreteCategory.congr_hom (φ.naturality f.op)
          (Y.proj.app (Opposite.op ⦋n⦌) y)).symm
        (congrArg (φ.app (Opposite.op ⦋m⦌))
          (ConcreteCategory.congr_hom (Y.proj.naturality f.op) y).symm))
      ((u.comp m (Y.base.map f.op y) i).app k x)
      (u.naturality f y i k x)
  marked_compat e he := τ.app_marked _ _ (u.marked_compat e he)

/-- Universal property of marked straightening `St_φ^+(Y)` as the left adjoint to `Un_φ^+`
(HTT §3.2.1.2): `(St, u)` represents morphisms `UnPlusHom C φ Y F`. -/
def IsStraightening {S : SSet.{0}} (C : Type) [Category.{0} C] [SimplicialCategory C]
    (φ : S ⟶ SimplicialNerve C) (Y : MarkedSSetOver S)
    (St : MarkedSimplicialFunctor C) (u : UnPlusHom C φ Y St) : Prop :=
  ∀ (F : MarkedSimplicialFunctor C),
    Function.Bijective (fun τ : MarkedNatTrans St F => u.postcomp τ)

/-- MO 333754: If `X` is a quasicategory and `φ = id : ℭ[X] → ℭ[X]`, are all edges of the marked
simplicial set `St_φ^+(X^♯)(x)` marked for every vertex `x ∈ ℭ[X]_0`? -/
theorem main :
    ∀ (X : SSet.{0}) [SSet.Quasicategory X]
      (C : Type) [Category.{0} C] [SimplicialCategory C]
      (η : X ⟶ SimplicialNerve C) (_hC : IsRigidification X C η)
      (St : MarkedSimplicialFunctor C)
      (u : UnPlusHom C η (MarkedSSetOver.sharpSelf X) St)
      (_hSt : IsStraightening C η (MarkedSSetOver.sharpSelf X) St u)
      (x : C),
      (St.obj x).IsSharp := by
  sorry

end OMA.S_mo_333754
