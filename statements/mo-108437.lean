import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Cohomology of a sheaf with only one stalk

Source: https://mathoverflow.net/questions/108437

Let `X` be an integral proper scheme over a henselian discrete valuation ring `R`, and let `F`
be an abelian sheaf on the small Nisnevich site of `X` whose stalk at the generic point of `X`
is non-zero and whose stalks at all other points of `X` vanish. Does it follow that all
Nisnevich cohomology groups `H^n(X_Nis, F)` (for `n >= 0`, including `H^0` as clarified by the
author, matching Milne's Arithmetic Duality Theorems II Prop. 1.1(a) when `X = Spec R`) vanish?
-/

open AlgebraicGeometry CategoryTheory Opposite

namespace OMA.S_mo_108437

/-- The small Nisnevich precoverage on the category `X.Etale` of schemes étale over `X`: a
presieve `S` on `W` is covering if every point `w : W` lifts along some morphism in `S` to a
point inducing an isomorphism on residue fields. -/
def smallNisnevichPrecoverage (X : Scheme.{0}) : Precoverage X.Etale where
  coverings W S :=
    ∀ w : W.left, ∃ (Z : X.Etale) (g : Z ⟶ W), S g ∧
      ∃ z : Z.left, g.left z = w ∧ IsIso (g.left.residueFieldMap z)

/-- The small Nisnevich Grothendieck topology on `X.Etale`. -/
def smallNisnevichTopology (X : Scheme.{0}) : GrothendieckTopology X.Etale :=
  (smallNisnevichPrecoverage X).toGrothendieck

/-- An abelian Nisnevich sheaf `F` on `X` has vanishing stalk at `x : X` if every section of `F`
over a pointed Nisnevich neighborhood `(U, u)` of `x` (an étale `X`-scheme `U` with `u ↦ x` and
`κ(x) ≅ κ(u)`) vanishes after pullback along a morphism of pointed Nisnevich neighborhoods
`(V, v) ⟶ (U, u)`, i.e., the filtered colimit stalk `colim_{(U, u)} F(U)` is zero. -/
def HasZeroNisnevichStalk {X : Scheme.{0}}
    (F : Sheaf (smallNisnevichTopology X) AddCommGrpCat.{0}) (x : X) : Prop :=
  ∀ (U : X.Etale) (u : U.left), U.hom u = x → IsIso (U.hom.residueFieldMap u) →
    ∀ s : F.obj.obj (op U),
      ∃ (V : X.Etale) (v : V.left) (g : V ⟶ U),
        g.left v = u ∧ IsIso (V.hom.residueFieldMap v) ∧ F.obj.map g.op s = 0

/-- Every abelian sheaf `F` on the small Nisnevich site of an integral proper scheme `X` over a
henselian discrete valuation ring `R`, whose Nisnevich stalk is non-zero at the generic point
of `X` and zero at all other points of `X`, has vanishing Nisnevich cohomology `H^n(X_Nis, F)`
for all `n ≥ 0`. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R],
      IsDiscreteValuationRing R → HenselianLocalRing R →
      ∀ (X : Scheme.{0}) [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
        [HasSheafify (smallNisnevichTopology X) AddCommGrpCat.{0}]
        [HasExt.{0} (Sheaf (smallNisnevichTopology X) AddCommGrpCat.{0})]
        (F : Sheaf (smallNisnevichTopology X) AddCommGrpCat.{0}),
        ¬ HasZeroNisnevichStalk F (genericPoint X) →
        (∀ x : X, x ≠ genericPoint X → HasZeroNisnevichStalk F x) →
        ∀ n : ℕ, Subsingleton (F.H n) := by
  sorry

end OMA.S_mo_108437
