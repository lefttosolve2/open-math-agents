import Mathlib

/-!
# Is `ℤ_tr(X)` a cdh sheaf?

Source: https://mathoverflow.net/questions/433573

Question (Nanjun Yang): Suppose `X ∈ Sm / k`. Is the sheaf with transfers `ℤ_tr(X)` a cdh sheaf?
Its sections are finite correspondences.

Formalization:
* `SmScheme k` represents a smooth separated scheme of finite type (`Smooth`, `IsSeparated`,
  `QuasiCompact`) over `Spec k`, and `SmHom S T` is a `k`-morphism `S ⟶ T`.
* For an integral `S : SmScheme k` and `X : SmScheme k`, `ElemCor S X` is the set of elementary
  finite correspondences from `S` to `X`: underlying sets `Z ⊆ S ×_k X` of integral closed
  subschemes `W ⊆ S ×_k X` whose projection `W ⟶ S` is finite and surjective
  (Mazza–Voevodsky–Weibel, Definition 1.1). `ZtrGroup S X = ElemCor S X →₀ ℤ` is the free
  abelian group of finite correspondences `ℤ_tr(X)(S)`.
* `ZtrPresheaf k X` packages the contravariant functor structure of `ℤ_tr(X)` on integral
  schemes in `Sm / k` via its three defining pullback properties: functoriality, compatibility
  with graphs of morphisms (`g* [Γ_f] = [Γ_{g ≫ f}]`), and flat restriction along open
  immersions (`j* [W] = [(j ×_k id_X)⁻¹(W)]`).
* `SmoothBlowupSquare k` packages a smooth abstract blowup square (distinguished cdh square)
  in `Sm / k`, and `SatisfiesCdhBlowupGluing F` is the cdh blowup-gluing condition
  (necessary for any cdh sheaf by Voevodsky's cdh-sheaf characterization).
* `main` states the affirmative answer over some field `k`; its negation proves that over
  every field `k` there exists `X ∈ Sm / k` (namely `ℙ¹_k`) for which `ℤ_tr(X)` is not a cdh
  sheaf.
-/

namespace OMA.S_mo_433573

open AlgebraicGeometry CategoryTheory Limits

/-- A smooth separated scheme of finite type over `Spec k` (`Sm / k`). -/
structure SmScheme (k : Type) [Field k] where
  scheme : Scheme.{0}
  struct : scheme ⟶ Spec (CommRingCat.of k)
  [smooth : Smooth struct]
  [separated : IsSeparated struct]
  [qc : QuasiCompact struct]

instance {k : Type} [Field k] (S : SmScheme k) : Smooth S.struct := S.smooth
instance {k : Type} [Field k] (S : SmScheme k) : IsSeparated S.struct := S.separated
instance {k : Type} [Field k] (S : SmScheme k) : QuasiCompact S.struct := S.qc

/-- A morphism over `Spec k` between objects of `Sm / k`. -/
structure SmHom {k : Type} [Field k] (S T : SmScheme k) where
  hom : S.scheme ⟶ T.scheme
  comm : hom ≫ T.struct = S.struct

/-- Identity morphism in `Sm / k`. -/
def SmHom.id {k : Type} [Field k] (S : SmScheme k) : SmHom S S :=
  ⟨𝟙 S.scheme, Category.id_comp S.struct⟩

/-- Composition of morphisms in `Sm / k`. -/
def SmHom.comp {k : Type} [Field k] {R S T : SmScheme k} (g : SmHom R S) (h : SmHom S T) :
    SmHom R T :=
  ⟨g.hom ≫ h.hom, (Category.assoc g.hom h.hom T.struct).trans
    ((congrArg (fun m => g.hom ≫ m) h.comm).trans g.comm)⟩

/-- The fiber product `S ×_k X` in `Scheme`. -/
noncomputable abbrev prodScheme {k : Type} [Field k] (S X : SmScheme k) : Scheme.{0} :=
  pullback S.struct X.struct

/-- An elementary finite correspondence from `S` to `X`: the underlying subset of an integral
closed subscheme `W ⊆ S ×_k X` whose projection `W ⟶ S` is finite and surjective. -/
def IsElemCor {k : Type} [Field k] (S X : SmScheme k)
    (Z : Set (prodScheme S X)) : Prop :=
  ∃ (W : Scheme.{0}) (i : W ⟶ prodScheme S X),
    IsIntegral W ∧ IsClosedImmersion i ∧ Set.range i = Z ∧
      IsFinite (i ≫ pullback.fst S.struct X.struct) ∧
      Surjective (i ≫ pullback.fst S.struct X.struct)

/-- The type of elementary finite correspondences from `S` to `X`. -/
abbrev ElemCor {k : Type} [Field k] (S X : SmScheme k) : Type :=
  { Z : Set (prodScheme S X) // IsElemCor S X Z }

/-- The abelian group `ℤ_tr(X)(S)` of finite correspondences from `S` to `X`. -/
abbrev ZtrGroup {k : Type} [Field k] (S X : SmScheme k) : Type :=
  ElemCor S X →₀ ℤ

/-- The underlying set of the graph `Γ_f ⊆ S ×_k X` of a `k`-morphism `f : S ⟶ X`. -/
noncomputable def graphSet {k : Type} [Field k] {S X : SmScheme k} (f : SmHom S X) :
    Set (prodScheme S X) :=
  Set.range (pullback.lift (𝟙 S.scheme) f.hom
    ((Category.id_comp S.struct).trans f.comm.symm))

/-- The preimage of a subset `Z ⊆ S ×_k X` along `j ×_k id_X : U ×_k X ⟶ S ×_k X`. -/
noncomputable def preimageCorSet {k : Type} [Field k] {U S X : SmScheme k}
    (j : SmHom U S) (Z : Set (prodScheme S X)) :
    Set (prodScheme U X) :=
  (pullback.map U.struct X.struct S.struct X.struct j.hom (𝟙 X.scheme)
    (𝟙 (Spec (CommRingCat.of k)))
    ((Category.comp_id U.struct).trans j.comm.symm)
    ((Category.comp_id X.struct).trans (Category.id_comp X.struct).symm)) ⁻¹' Z

/-- A contravariant presheaf structure on `S ↦ ℤ_tr(X)(S)` over integral smooth `k`-schemes
satisfying the standard functoriality, graph, and open-immersion restriction axioms of
Voevodsky's `ℤ_tr(X)`. -/
structure ZtrPresheaf (k : Type) [Field k] (X : SmScheme k) where
  map : ∀ {S T : SmScheme k} [IsIntegral S.scheme] [IsIntegral T.scheme],
    SmHom T S → (ZtrGroup S X →+ ZtrGroup T X)
  map_id : ∀ (S : SmScheme k) [IsIntegral S.scheme],
    map (SmHom.id S) = AddMonoidHom.id (ZtrGroup S X)
  map_comp : ∀ {R S T : SmScheme k} [IsIntegral R.scheme] [IsIntegral S.scheme]
    [IsIntegral T.scheme] (g : SmHom R S) (h : SmHom S T),
    map (SmHom.comp g h) = (map g).comp (map h)
  map_graph : ∀ {S T : SmScheme k} [IsIntegral S.scheme] [IsIntegral T.scheme]
    (g : SmHom T S) (f : SmHom S X)
    (hS : IsElemCor S X (graphSet f))
    (hT : IsElemCor T X (graphSet (SmHom.comp g f))),
    map g (Finsupp.single ⟨graphSet f, hS⟩ 1) =
      Finsupp.single ⟨graphSet (SmHom.comp g f), hT⟩ 1
  map_open : ∀ {U S : SmScheme k} [IsIntegral U.scheme] [IsIntegral S.scheme]
    (j : SmHom U S) [IsOpenImmersion j.hom] (W : ElemCor S X)
    (hU : IsElemCor U X (preimageCorSet j W.1)),
    map j (Finsupp.single W 1) = Finsupp.single ⟨preimageCorSet j W.1, hU⟩ 1

/-- A smooth abstract blowup square (distinguished cdh square) in `Sm / k`. -/
structure SmoothBlowupSquare (k : Type) [Field k] where
  Y : SmScheme k
  Z : SmScheme k
  Y' : SmScheme k
  E : SmScheme k
  U : SmScheme k
  [intY : IsIntegral Y.scheme]
  [intZ : IsIntegral Z.scheme]
  [intY' : IsIntegral Y'.scheme]
  [intE : IsIntegral E.scheme]
  [intU : IsIntegral U.scheme]
  p : SmHom Y' Y
  iZ : SmHom Z Y
  iE : SmHom E Y'
  q : SmHom E Z
  j : SmHom U Y
  j' : SmHom U Y'
  [proper_p : IsProper p.hom]
  [closed_iZ : IsClosedImmersion iZ.hom]
  [open_j : IsOpenImmersion j.hom]
  [open_j' : IsOpenImmersion j'.hom]
  isPullback_sq : IsPullback iE.hom q.hom p.hom iZ.hom
  comp_open : j'.hom ≫ p.hom = j.hom
  range_j : Set.range j.hom = (Set.range iZ.hom)ᶜ
  range_j' : Set.range j'.hom = (Set.range iE.hom)ᶜ

instance {k : Type} [Field k] (sq : SmoothBlowupSquare k) : IsIntegral sq.Y.scheme := sq.intY
instance {k : Type} [Field k] (sq : SmoothBlowupSquare k) : IsIntegral sq.Z.scheme := sq.intZ
instance {k : Type} [Field k] (sq : SmoothBlowupSquare k) : IsIntegral sq.Y'.scheme := sq.intY'
instance {k : Type} [Field k] (sq : SmoothBlowupSquare k) : IsIntegral sq.E.scheme := sq.intE
instance {k : Type} [Field k] (sq : SmoothBlowupSquare k) : IsIntegral sq.U.scheme := sq.intU
instance {k : Type} [Field k] (sq : SmoothBlowupSquare k) : IsProper sq.p.hom := sq.proper_p
instance {k : Type} [Field k] (sq : SmoothBlowupSquare k) : IsClosedImmersion sq.iZ.hom :=
  sq.closed_iZ
instance {k : Type} [Field k] (sq : SmoothBlowupSquare k) : IsOpenImmersion sq.j.hom := sq.open_j
instance {k : Type} [Field k] (sq : SmoothBlowupSquare k) : IsOpenImmersion sq.j'.hom := sq.open_j'

/-- The cdh blowup-gluing condition: every pair `(α, γ) ∈ F(Y') × F(Z)` agreeing on `E`
glues to a section `β ∈ F(Y)` for every smooth abstract blowup square. -/
def SatisfiesCdhBlowupGluing {k : Type} [Field k] {X : SmScheme k}
    (F : ZtrPresheaf k X) : Prop :=
  ∀ sq : SmoothBlowupSquare k,
    ∀ (α : ZtrGroup sq.Y' X) (γ : ZtrGroup sq.Z X),
      F.map sq.iE α = F.map sq.q γ →
      ∃ β : ZtrGroup sq.Y X, F.map sq.p β = α ∧ F.map sq.iZ β = γ

/-- Affirmative statement of MO 433573 (over some field `k`, `ℤ_tr(X)` satisfies cdh
blowup gluing for every `X ∈ Sm / k`). -/
theorem main :
    ∃ (k : Type) (_ : Field k),
      ∀ (X : SmScheme k),
        ∃ F : ZtrPresheaf k X, SatisfiesCdhBlowupGluing F := by
  sorry

end OMA.S_mo_433573
