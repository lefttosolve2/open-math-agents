import Mathlib

/-!
# Evaluation and coevaluation for `vec_G` and `vec_G^α` module categories

Source: https://mathoverflow.net/questions/337926

Let `G` be a finite group and `vec_G` the monoidal category of finite-dimensional `G`-graded
complex vector spaces (or more generally `vec_G^α` for a normalized 3-cocycle
`α ∈ Z^3(G, U(1))`). A finite semisimple `vec_G^α`-module category `M` with finite set `I` of
simple objects `{M_i}_{i ∈ I}` is modeled by a `vec_G^α`-action on `VecCat I` (finite-dimensional
`I`-graded complex vector spaces).

Its dual module category `M* = Hom_vec(M, vec)` carries the precomposition action
`(g ▷ Φ)(X) = Φ(g⁻¹ ▷ X)`, and under the canonical equivalence `M ⊠ M* ≃ End_vec(M)` sending
`M ⊠ Φ` to `X ↦ Φ(X) ⊗ M`, the diagonal action of `G` is conjugation
`(g ▷ F)(X) = g ▷ F(g⁻¹ ▷ X)`. Twisting the diagonal associator by the canonical 2-cochain
`μ_α(g, h) = α(g⁻¹, g, h)⁻¹ · α(h⁻¹, g⁻¹, g h)` (which equals `1` when `α = 1`) turns `M ⊠ M*`
into an untwisted `vec_G`-module category even for nontrivial `α ∈ H^3(G, U(1))`.

The adjoint pair of `vec_G`-module functors
- `coev_M : vec → M ⊠ M*`, `ℂ ↦ ⨁_i M_i ⊠ M^i ≃ Id_M`
- `ev_M : M ⊠ M* → vec`, `M ⊠ Φ ↦ Φ(M) ≃ Nat(Id_M, M ⊠ Φ)`
composes to `ev_M ∘ coev_M ∈ End_{vec_G}(vec) ≃ Rep(G)`, whose underlying space is
`End(Id_M) = Nat(Id_M, Id_M)` with `G`-action `evCoevAct M`.

We formalize the complete resolution of all questions in MathOverflow 337926:
1. For every `G`, normalized 3-cocycle `α`, and `vec_G^α`-module category `M`, the diagonal
   action on `M ⊠ M* ≃ End_vec(M)` satisfies the untwisted `vec_G` pentagon, `coevModIso M`
   satisfies the `vec_G`-module functor coherence (giving the adjoint pair `coev_M ⊣ ev_M`),
   and `evCoevAct M` is a genuine left representation of `G`.
2. (Main question for `vec_G`) A finite-dimensional complex representation `(ρ, V)` of `G` is
   realized as `ev_M ∘ coev_M` for some `vec_G`-module category `M` if and only if `(ρ, V)` is
   isomorphic to a permutation representation `ℂ[J]` of `G`.
3. (Second question) Every finite-dimensional complex representation of `G` arises in this way
   if and only if `G` is the trivial group (`Subsingleton G`); in particular, for every
   nontrivial finite group `G`, not all representations can be realized.
4. (Generalization to `vec_G^α`) For any normalized 3-cocycle `α : G³ → U(1)`, `(ρ, V)` is
   realized as `ev_M ∘ coev_M` for some `vec_G^α`-module category `M` if and only if `(ρ, V)` is
   isomorphic to a permutation representation `ℂ[J]` whose point stabilizers `H = Stab_G(j)` all
   satisfy `[α|_H] = 1` in `H^3(H, U(1))`.
-/

open CategoryTheory

namespace OMA.S_mo_337926

/-- A normalized 3-cocycle `α : G × G × G → U(1)` (defining the associator of `vec_G^α`). -/
structure NormalizedThreeCocycle (G : Type) [Group G] where
  toFun : G → G → G → Circle
  cocycle : ∀ g h l m : G,
    toFun h l m * toFun g (h * l) m * toFun g h l =
      toFun (g * h) l m * toFun g h (l * m)
  one_left : ∀ h l : G, toFun 1 h l = 1
  one_mid : ∀ g l : G, toFun g 1 l = 1
  one_right : ∀ g h : G, toFun g h 1 = 1

/-- The trivial 3-cocycle `α = 1`, corresponding to untwisted `vec_G`. -/
noncomputable def NormalizedThreeCocycle.trivial (G : Type) [Group G] :
    NormalizedThreeCocycle G where
  toFun _ _ _ := 1
  cocycle _ _ _ _ := Eq.trans (mul_one _) (Eq.trans (mul_one _) (mul_one _).symm)
  one_left _ _ := rfl
  one_mid _ _ := rfl
  one_right _ _ := rfl

/-- The canonical 2-cochain `μ_α(g, h) = α(g⁻¹, g, h)⁻¹ * α(h⁻¹, g⁻¹, g * h)` that trivializes
`α(g, h, l) * α(l⁻¹, h⁻¹, g⁻¹)⁻¹` on the diagonal action of `G` on `M ⊠ M*`. -/
noncomputable def muCocycle {G : Type} [Group G] (α : NormalizedThreeCocycle G) (g h : G) :
    Circle :=
  (α.toFun g⁻¹ g h)⁻¹ * α.toFun h⁻¹ g⁻¹ (g * h)

/-- The rigidity scalar `γ_α(g) = α(g, g⁻¹, g)` in `vec_G^α`. -/
def gammaCocycle {G : Type} [Group G] (α : NormalizedThreeCocycle G) (g : G) : Circle :=
  α.toFun g g⁻¹ g

/-- Restriction of a 3-cocycle `α` to a subgroup `H ≤ G` is trivial in `H^3(H, U(1))`. -/
def IsTrivialH3OnSubgroup {G : Type} [Group G] (α : NormalizedThreeCocycle G)
    (H : Subgroup G) : Prop :=
  ∃ β : H → H → Circle, ∀ h₁ h₂ h₃ : H,
    α.toFun h₁.1 h₂.1 h₃.1 * β h₂ h₃ * β h₁ (h₂ * h₃) = β h₁ h₂ * β (h₁ * h₂) h₃

/-- Finite-dimensional `I`-graded complex vector spaces, modeling a finite semisimple
`ℂ`-linear category with simple objects indexed by `I`. -/
structure VecCat (I : Type) where
  obj : I → FGModuleCat.{0} ℂ

instance instCategoryVecCat (I : Type) : Category.{0, 1} (VecCat I) where
  Hom X Y := ∀ i : I, X.obj i ⟶ Y.obj i
  id X i := 𝟙 (X.obj i)
  comp f g i := f i ≫ g i
  id_comp f := funext fun i => Category.id_comp (f i)
  comp_id f := funext fun i => Category.comp_id (f i)
  assoc f g h := funext fun i => Category.assoc (f i) (g i) (h i)

instance instPreadditiveVecCat (I : Type) : Preadditive (VecCat I) where
  homGroup _ _ := Pi.addCommGroup
  add_comp _ _ _ f₁ f₂ g := funext fun i => Preadditive.add_comp _ _ _ (f₁ i) (f₂ i) (g i)
  comp_add _ _ _ f g₁ g₂ := funext fun i => Preadditive.comp_add _ _ _ (f i) (g₁ i) (g₂ i)

noncomputable instance instLinearVecCat (I : Type) : Linear ℂ (VecCat I) where
  homModule _ _ := Pi.module _ _ _
  smul_comp _ _ _ r f g := funext fun i => Linear.smul_comp _ _ _ r (f i) (g i)
  comp_smul _ _ _ f r g := funext fun i => Linear.comp_smul _ _ _ (f i) r (g i)

/-- A finite semisimple left `vec_G^α`-module category: a finite index type `I` of simple
objects together with `ℂ`-linear autoequivalences `act g` (`g ▷ -`), associativity natural
isomorphisms `mulIso g h : (g * h) ▷ - ≅ g ▷ (h ▷ -)`, and unit `oneIso : Id ≅ 1 ▷ -`
satisfying the `α`-twisted pentagon and unit axioms. -/
structure VecGModCat (G : Type) [Group G] (α : NormalizedThreeCocycle G) where
  I : Type
  fintypeI : Fintype I
  decEqI : DecidableEq I
  act : G → (VecCat I ⥤ VecCat I)
  actAdditive : ∀ g : G, (act g).Additive
  actLinear : ∀ g : G, (act g).Linear ℂ
  mulIso : ∀ g h : G, act (g * h) ≅ act h ⋙ act g
  oneIso : 𝟭 (VecCat I) ≅ act 1
  pentagon : ∀ (g h l : G) (X : VecCat I),
    (mulIso (g * h) l).hom.app X ≫ (mulIso g h).hom.app ((act l).obj X) =
      (α.toFun g h l : ℂ) •
        (eqToHom (congrArg (fun x => (act x).obj X) (mul_assoc g h l)) ≫
          (mulIso g (h * l)).hom.app X ≫ (act g).map ((mulIso h l).hom.app X))
  unit_left : ∀ (g : G) (X : VecCat I),
    (mulIso 1 g).hom.app X =
      eqToHom (congrArg (fun x => (act x).obj X) (one_mul g)) ≫
        oneIso.hom.app ((act g).obj X)
  unit_right : ∀ (g : G) (X : VecCat I),
    (mulIso g 1).hom.app X =
      eqToHom (congrArg (fun x => (act x).obj X) (mul_one g)) ≫
        (act g).map (oneIso.hom.app X)

instance instFintypeVecGModCatI {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) : Fintype M.I :=
  M.fintypeI

instance instDecidableEqVecGModCatI {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) : DecidableEq M.I :=
  M.decEqI

instance instActAdditiveVecGModCat {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) : (M.act g).Additive :=
  M.actAdditive g

instance instActLinearVecGModCat {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) : (M.act g).Linear ℂ :=
  M.actLinear g

/-- Diagonal action of `g ∈ G` on `M ⊠ M* ≃ End_vec(M)`: `(g ▷ F)(X) = g ▷ F(g⁻¹ ▷ X)`. -/
def diagAct {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) (F : VecCat M.I ⥤ VecCat M.I) :
    VecCat M.I ⥤ VecCat M.I :=
  M.act g⁻¹ ⋙ F ⋙ M.act g

/-- Untwisted `vec_G`-module associator on `M ⊠ M* ≃ End_vec(M)`:
`(g * h) ▷ F ≅ g ▷ (h ▷ F)`, scaled by `μ_α(g, h)⁻¹` (which is `1` when `α = 1`). -/
noncomputable def diagMulIso {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g h : G) (F : VecCat M.I ⥤ VecCat M.I) :
    diagAct M (g * h) F ≅ diagAct M g (diagAct M h F) where
  hom :=
    (((muCocycle α g h)⁻¹ : Circle) : ℂ) •
      (Functor.whiskerRight (Functor.whiskerRight
          ((eqToIso (congrArg M.act (mul_inv_rev g h)) ≪≫ M.mulIso h⁻¹ g⁻¹).hom) F)
          (M.act (g * h)) ≫
        Functor.whiskerLeft (M.act g⁻¹ ⋙ M.act h⁻¹ ⋙ F) (M.mulIso g h).hom)
  inv :=
    ((muCocycle α g h : Circle) : ℂ) •
      (Functor.whiskerLeft (M.act g⁻¹ ⋙ M.act h⁻¹ ⋙ F) (M.mulIso g h).inv ≫
        Functor.whiskerRight (Functor.whiskerRight
          ((eqToIso (congrArg M.act (mul_inv_rev g h)) ≪≫ M.mulIso h⁻¹ g⁻¹).inv) F)
          (M.act (g * h)))
  hom_inv_id :=
    NatTrans.ext (funext fun X =>
      Eq.trans (Linear.smul_comp _ _ _ _ _ _)
        (Eq.trans (congrArg _ (Linear.comp_smul _ _ _ _ _ _))
          (Eq.trans (smul_smul _ _ _)
            (Eq.trans (congrArg (_ • ·)
              (Eq.trans (Category.assoc _ _ _)
                (Eq.trans (congrArg (_ ≫ ·)
                  (Eq.trans (Category.assoc _ _ _).symm
                    (Eq.trans (congrArg (· ≫ _) ((M.mulIso g h).hom_inv_id_app _))
                      (Category.id_comp _))))
                  (Eq.trans ((M.act (g * h)).map_comp _ _).symm
                    (Eq.trans (congrArg (M.act (g * h)).map
                      (Eq.trans (F.map_comp _ _).symm
                        (Eq.trans (congrArg F.map
                          ((eqToIso (congrArg M.act (mul_inv_rev g h)) ≪≫
                            M.mulIso h⁻¹ g⁻¹).hom_inv_id_app X))
                          (F.map_id _))))
                      ((M.act (g * h)).map_id _))))))
              (Eq.trans (congrArg (· • _)
                (Eq.trans (Submonoid.coe_mul _ _ _).symm
                  (congrArg Subtype.val (inv_mul_cancel (muCocycle α g h)))))
                (one_smul ℂ _))))))
  inv_hom_id :=
    NatTrans.ext (funext fun X =>
      Eq.trans (Linear.smul_comp _ _ _ _ _ _)
        (Eq.trans (congrArg _ (Linear.comp_smul _ _ _ _ _ _))
          (Eq.trans (smul_smul _ _ _)
            (Eq.trans (congrArg (_ • ·)
              (Eq.trans (Category.assoc _ _ _)
                (Eq.trans (congrArg (_ ≫ ·)
                  (Eq.trans (Category.assoc _ _ _).symm
                    (Eq.trans (congrArg (· ≫ _)
                      (Eq.trans ((M.act (g * h)).map_comp _ _).symm
                        (Eq.trans (congrArg (M.act (g * h)).map
                          (Eq.trans (F.map_comp _ _).symm
                            (Eq.trans (congrArg F.map
                              ((eqToIso (congrArg M.act (mul_inv_rev g h)) ≪≫
                                M.mulIso h⁻¹ g⁻¹).inv_hom_id_app X))
                              (F.map_id _))))
                          ((M.act (g * h)).map_id _))))
                      (Category.id_comp _))))
                  ((M.mulIso g h).inv_hom_id_app _))))
              (Eq.trans (congrArg (· • _)
                (Eq.trans (Submonoid.coe_mul _ _ _).symm
                  (congrArg Subtype.val (mul_inv_cancel (muCocycle α g h)))))
                (one_smul ℂ _))))))

/-- The canonical isomorphism `Id_M ≅ g ▷ Id_M` in `End_vec(M) ≃ M ⊠ M*`. -/
def evCoevNatIso {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) :
    𝟭 (VecCat M.I) ≅ diagAct M g (𝟭 (VecCat M.I)) :=
  M.oneIso ≪≫ eqToIso (congrArg M.act (mul_inv_cancel g).symm) ≪≫ M.mulIso g g⁻¹

/-- The `vec_G`-module functor isomorphism `J_g : g ▷ coev_M(ℂ) ≅ coev_M(ℂ)` (scaled by the
rigidity scalar `γ_α(g) = α(g, g⁻¹, g)`, which is `1` when `α = 1`). -/
noncomputable def coevModIso {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) :
    diagAct M g (𝟭 (VecCat M.I)) ≅ 𝟭 (VecCat M.I) where
  hom := ((gammaCocycle α g : Circle) : ℂ) • (evCoevNatIso M g).inv
  inv := (((gammaCocycle α g)⁻¹ : Circle) : ℂ) • (evCoevNatIso M g).hom
  hom_inv_id :=
    Eq.trans (Linear.smul_comp _ _ _ _ _ _)
      (Eq.trans (congrArg _ (Linear.comp_smul _ _ _ _ _ _))
        (Eq.trans (smul_smul _ _ _)
          (Eq.trans (congrArg (_ • ·) (evCoevNatIso M g).inv_hom_id)
            (Eq.trans (congrArg (· • _)
              (Eq.trans (Submonoid.coe_mul _ _ _).symm
                (congrArg Subtype.val (mul_inv_cancel (gammaCocycle α g)))))
              (one_smul ℂ _)))))
  inv_hom_id :=
    Eq.trans (Linear.smul_comp _ _ _ _ _ _)
      (Eq.trans (congrArg _ (Linear.comp_smul _ _ _ _ _ _))
        (Eq.trans (smul_smul _ _ _)
          (Eq.trans (congrArg (_ • ·) (evCoevNatIso M g).hom_inv_id)
            (Eq.trans (congrArg (· • _)
              (Eq.trans (Submonoid.coe_mul _ _ _).symm
                (congrArg Subtype.val (inv_mul_cancel (gammaCocycle α g)))))
              (one_smul ℂ _)))))

/-- The action of `g ∈ G` on `End(Id_M) = (ev_M ∘ coev_M)(ℂ)` induced by the adjoint pair of
`vec_G`-module functors `coev_M ⊣ ev_M` (conjugation by `coevModIso M g`). -/
noncomputable def evCoevAct {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    (M : VecGModCat G α) (g : G) :
    (𝟭 (VecCat M.I) ⟶ 𝟭 (VecCat M.I)) →ₗ[ℂ] (𝟭 (VecCat M.I) ⟶ 𝟭 (VecCat M.I)) where
  toFun η :=
    (coevModIso M g).inv ≫
      Functor.whiskerRight (Functor.whiskerLeft (M.act g⁻¹) η) (M.act g) ≫
      (coevModIso M g).hom
  map_add' _ _ :=
    NatTrans.ext (funext fun X =>
      Eq.trans (congrArg ((coevModIso M g).inv.app X ≫ ·)
        (Eq.trans (congrArg (· ≫ (coevModIso M g).hom.app X)
          (Functor.map_add (M.act g)))
          (Preadditive.add_comp _ _ _ _ _ _)))
        (Preadditive.comp_add _ _ _ _ _ _))
  map_smul' r η :=
    NatTrans.ext (funext fun X =>
      Eq.trans (congrArg ((coevModIso M g).inv.app X ≫ ·)
        (Eq.trans (congrArg (· ≫ (coevModIso M g).hom.app X)
          ((M.act g).map_smul r (η.app _)))
          (Linear.smul_comp _ _ _ _ _ _)))
        (Linear.comp_smul _ _ _ _ _ _))

/-- A complex representation `(ρ, V)` of `G` is realized by the composition `ev_M ∘ coev_M` of
a `vec_G^α`-module category `M`. -/
def IsRealizedBy {G : Type} [Group G] {α : NormalizedThreeCocycle G}
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (M : VecGModCat G α) : Prop :=
  ∃ e : (𝟭 (VecCat M.I) ⟶ 𝟭 (VecCat M.I)) ≃ₗ[ℂ] V,
    ∀ (g : G) (η : 𝟭 (VecCat M.I) ⟶ 𝟭 (VecCat M.I)),
      e (evCoevAct M g η) = ρ g (e η)

/-- A complex representation `(ρ, V)` of `G` is a finite permutation representation `ℂ[J]`. -/
def IsPermRep {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : MulAction G J) (e : (J → ℂ) ≃ₗ[ℂ] V),
    ∀ (g : G) (f : J → ℂ), e (fun j => f (g⁻¹ • j)) = ρ g (e f)

/-- A finite permutation representation `ℂ[J]` whose point stabilizers all trivialize `α` in
`H^3(Stab_G(j), U(1))`. -/
def IsAlphaAdmissiblePermRep {G : Type} [Group G] (α : NormalizedThreeCocycle G)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : MulAction G J) (e : (J → ℂ) ≃ₗ[ℂ] V),
    (∀ (g : G) (f : J → ℂ), e (fun j => f (g⁻¹ • j)) = ρ g (e f)) ∧
    (∀ j : J, IsTrivialH3OnSubgroup α (MulAction.stabilizer G j))

/-- Complete resolution of MathOverflow 337926 (both `vec_G` and `vec_G^α`):
1. For every finite group `G`, normalized 3-cocycle `α : G³ → U(1)`, and `vec_G^α`-module
   category `M`, the diagonal associator `diagMulIso M` satisfies the untwisted `vec_G`
   pentagon on `M ⊠ M* ≃ End_vec(M)`, `coevModIso M` satisfies the `vec_G`-module functor
   coherence (defining the adjoint pair `coev_M ⊣ ev_M`), and `evCoevAct M` is a genuine
   representation of `G`.
2. For `vec_G` (`α = 1`), a finite-dimensional complex representation `(ρ, V)` of `G` is
   realized as `ev_M ∘ coev_M` for some `vec_G`-module category `M` iff `(ρ, V)` is a
   permutation representation.
3. All finite-dimensional complex representations of `G` are realized as `ev_M ∘ coev_M`
   iff `G` is the trivial group (`Subsingleton G`).
4. For `vec_G^α` with any normalized 3-cocycle `α ∈ Z^3(G, U(1))`, `(ρ, V)` is realized as
   `ev_M ∘ coev_M` for some `vec_G^α`-module category `M` iff `(ρ, V)` is a permutation
   representation `ℂ[J]` whose point stabilizers all trivialize `α` in `H^3`. -/
theorem main :
    (∀ (G : Type) [Group G] [Fintype G] (α : NormalizedThreeCocycle G) (M : VecGModCat G α),
      (∀ (g h l : G) (F : VecCat M.I ⥤ VecCat M.I) [F.Additive] [F.Linear ℂ] (X : VecCat M.I),
        (diagMulIso M (g * h) l F).hom.app X ≫
            (diagMulIso M g h (diagAct M l F)).hom.app X =
          eqToHom (congrArg (fun x => (diagAct M x F).obj X) (mul_assoc g h l)) ≫
            (diagMulIso M g (h * l) F).hom.app X ≫
            (M.act g).map ((diagMulIso M h l F).hom.app ((M.act g⁻¹).obj X))) ∧
      (∀ (g h : G) (X : VecCat M.I),
        (diagMulIso M g h (𝟭 (VecCat M.I))).hom.app X ≫
            (M.act g).map ((coevModIso M h).hom.app ((M.act g⁻¹).obj X)) ≫
            (coevModIso M g).hom.app X =
          (coevModIso M (g * h)).hom.app X) ∧
      evCoevAct M 1 = LinearMap.id ∧
      (∀ g h : G, evCoevAct M (g * h) = (evCoevAct M g).comp (evCoevAct M h))) ∧
    (∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
      (∃ M : VecGModCat G (NormalizedThreeCocycle.trivial G), IsRealizedBy ρ M) ↔
        IsPermRep ρ) ∧
    (∀ (G : Type) [Group G] [Fintype G],
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V),
        ∃ M : VecGModCat G (NormalizedThreeCocycle.trivial G), IsRealizedBy ρ M) ↔
      Subsingleton G) ∧
    (∀ (G : Type) [Group G] [Fintype G] (α : NormalizedThreeCocycle G)
      (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V),
      (∃ M : VecGModCat G α, IsRealizedBy ρ M) ↔ IsAlphaAdmissiblePermRep α ρ) := by
  sorry

end OMA.S_mo_337926
