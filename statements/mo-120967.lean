import Mathlib

/-!
# normal subgroup scheme of a group scheme

Source: https://mathoverflow.net/questions/120967
Credit: @SirMacke

Question (MathOverflow 120967, 2013, no answers). "Let `G` be a finite connected group scheme
over a field `k`, `H` be a subgroup scheme of `G`. We could take for each `T/k` the smallest
normal subgroup of `G(T)` containing `H(T)`. Thus we get a group functor. Let `N` be the fppf
sheafication of the group functor. Is `N` representable?"

`main` states the affirmative answer.

Objects and conventions:
* `k`-schemes are objects of `Over (Spec k)` (the big category `Sch/k`); a `k`-group scheme is an
  object `G` with a `GrpObj` structure (for the cartesian monoidal structure, i.e. fibre products
  over `Spec k`). `G(T) = (T ⟶ G)` with its group structure `Hom.group` (scoped instance in
  `CategoryTheory.MonObj`), and restriction along `T' ⟶ T` is a group homomorphism
  (`yonedaGrpObj`).
* *finite*: the structure morphism `G → Spec k` is finite (`IsFinite G.hom`);
  *connected*: the underlying topological space of `G` is connected (`ConnectedSpace G.left`).
* *subgroup scheme* `H` of `G`: a `k`-group scheme `H` with a homomorphism of group objects
  `i : H ⟶ G` (`IsMonHom i`) which is a closed immersion. (Over a field every subgroup scheme of
  a group scheme of finite type is closed, so this is the usual notion.) `H(T)` is identified with
  its image `{h ≫ i | h : T ⟶ H}` in `G(T)`.
* The group functor `T ↦ ⟨⟨H(T)⟩⟩`, the normal closure of `H(T)` in `G(T)`
  (`Subgroup.normalClosure`), is a subfunctor of the functor of points of `G`
  (`normalClosureFunctor`); restriction maps send normal closures into normal closures.
* The fppf topology on `Sch/k` is `Scheme.fppfTopology.over (Spec k)`. Mathlib's fppf
  sheafification is available for presheaves valued in `Type (u+1)`, so the presheaf is composed
  with `uliftFunctor` (the usual set-theoretic reading of presheaves on a big site).
* *representable*: there is a `k`-scheme `X` whose functor of points (again lifted to
  `Type (u+1)`) is isomorphic to the sheafification `N`. Only representability of the sheaf of
  sets is asked; the group structure on `X` is then automatic by Yoneda.
* Comments under the question discuss whether a variant ("largest normal subgroup contained in
  `H(T)`") is functorial; the question as posted is about the smallest normal subgroup
  containing `H(T)`, which is functorial, and that is what is stated here.
-/

namespace OMA.S_mo_120967

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonObj

universe u

/-- The category `Sch/k` of schemes over `Spec k`. -/
abbrev SchemeOver (k : Type u) [Field k] := Over (Spec (CommRingCat.of k))

/-- Restriction `G(T) → G(T')` along `f : T' ⟶ T`, as a group homomorphism. -/
def restrict {C : Type*} [Category C] [CartesianMonoidalCategory C] {G T T' : C} [GrpObj G]
    (f : T' ⟶ T) : (T ⟶ G) →* (T' ⟶ G) where
  toFun x := f ≫ x
  map_one' := by simp
  map_mul' a b := MonObj.comp_mul f a b

/-- `T ↦` the smallest normal subgroup of `G(T)` containing (the image of) `H(T)`,
as a subfunctor of the functor of points of `G`. -/
noncomputable def normalClosureFunctor {k : Type u} [Field k] {G H : SchemeOver k}
    [GrpObj G] [GrpObj H] (i : H ⟶ G) : Subfunctor (yoneda.obj G) where
  obj T := (Subgroup.normalClosure (Set.range fun h : unop T ⟶ H => h ≫ i) :
    Set (unop T ⟶ G))
  map {T T'} f := by
    intro x hx
    have h' : Set.range (fun h : unop T ⟶ H => h ≫ i) ⊆
        ((Subgroup.normalClosure (Set.range fun h : unop T' ⟶ H => h ≫ i)).comap
          (restrict (G := G) f.unop) : Set (unop T ⟶ G)) := by
      rintro _ ⟨h, rfl⟩
      exact Subgroup.subset_normalClosure ⟨f.unop ≫ h, Category.assoc _ _ _⟩
    exact Subgroup.normalClosure_le_normal h' hx

/-- The fppf topology on `Sch/k`. -/
noncomputable abbrev fppfOver (k : Type u) [Field k] : GrothendieckTopology (SchemeOver k) :=
  Scheme.fppfTopology.over (Spec (CommRingCat.of k))

/-- `N`: the fppf sheafification of `T ↦ ⟨⟨H(T)⟩⟩ ⊆ G(T)`. -/
noncomputable abbrev N {k : Type u} [Field k] {G H : SchemeOver k}
    [GrpObj G] [GrpObj H] (i : H ⟶ G) : Sheaf (fppfOver k) (Type (u + 1)) :=
  (presheafToSheaf (fppfOver k) (Type (u + 1))).obj
    ((normalClosureFunctor i).toFunctor ⋙ uliftFunctor.{u + 1})

theorem main : ∀ (k : Type u) [Field k] (G H : SchemeOver k) [GrpObj G] [GrpObj H]
    (i : H ⟶ G) [IsMonHom i],
    IsFinite G.hom → ConnectedSpace G.left → IsClosedImmersion i.left →
    ∃ X : SchemeOver k, Nonempty ((N i).obj ≅ yoneda.obj X ⋙ uliftFunctor.{u + 1}) := by
  sorry

end OMA.S_mo_120967
