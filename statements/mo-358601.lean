import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Detecting weak equivalence on free loop space homology

Source: https://mathoverflow.net/questions/358601

Given a continuous map `f : X -> Y` between unpointed CW-complexes inducing an isomorphism on
integral singular homology `H_*(X; Z) -> H_*(Y; Z)` and an isomorphism on integral singular
homology of the free loop spaces `H_*(X^(S^1); Z) -> H_*(Y^(S^1); Z)`, Question 1 asks whether `f`
must be a weak homotopy equivalence. Question 2 asks whether `f` must be a weak homotopy
equivalence if one further assumes that `f` induces an isomorphism `H_*(X^K; Z) -> H_*(Y^K; Z)` on
integral singular homology of the unpointed mapping spaces (with the compact-open topology) for
every finite CW-complex `K`.

Since Question 1 implies Question 2 (as `S^1` is a finite CW-complex), their disjunction `main` is
equivalent to Question 2, and its negation simultaneously refutes both Question 1 and Question 2.
-/

namespace OMA.S_mo_358601

open AlgebraicTopology CategoryTheory Topology

universe u

/-- The map on path components `pi_0(X) -> pi_0(Y)` induced by a continuous map `f : C(X, Y)`. -/
def zerothHomotopyMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.lift (fun x => Quotient.mk (pathSetoid Y) (f x))
    (fun _ _ h => Quotient.sound (h.map f.continuous))

/-- The map on the `n`-th homotopy group `pi_n(X, x) -> pi_n(Y, f x)` induced by `f : C(X, Y)`. -/
def homotopyGroupMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : X) :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y (f x) :=
  Quotient.lift
    (fun l => Quotient.mk (GenLoop.Homotopic.setoid (Fin n) (f x))
      ⟨f.comp l.val, fun t ht => congrArg f (l.property t ht)⟩)
    (fun _ _ h => Nonempty.elim h fun H => Quotient.sound ⟨{
      toContinuousMap := f.comp H.toContinuousMap
      map_zero_left := fun t => congrArg f (H.map_zero_left t)
      map_one_left := fun t => congrArg f (H.map_one_left t)
      prop' := fun s t ht => congrArg f (H.prop' s t ht) }⟩)

/-- A continuous map `f : C(X, Y)` is a weak homotopy equivalence if it induces bijections on
`pi_0` and on `pi_n(X, x) -> pi_n(Y, f x)` for all `n >= 1` and all basepoints `x : X`. -/
def IsWeakHomotopyEquivalence {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop :=
  Function.Bijective (zerothHomotopyMap f) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x : X, Function.Bijective (homotopyGroupMap f n x)

/-- The continuous postcomposition map `X^K -> Y^K` between unpointed mapping spaces endowed with
the compact-open topology. -/
def postcompMap (K : Type*) [TopologicalSpace K] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(C(K, X), C(K, Y)) :=
  ⟨f.comp, f.continuous_postcomp⟩

/-- The induced homomorphism `H_n(X; Z) -> H_n(Y; Z)` on `n`-th singular homology with integer
coefficients. -/
noncomputable def integralSingularHomologyMap {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (f : C(X, Y)) :
    ((singularHomologyFunctor AddCommGrpCat.{u} n).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))).obj (TopCat.of X) ⟶
    ((singularHomologyFunctor AddCommGrpCat.{u} n).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))).obj (TopCat.of Y) :=
  ((singularHomologyFunctor AddCommGrpCat.{u} n).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))).map (TopCat.ofHom f)

/-- Question 1: integral homology and free loop space integral homology detect weak homotopy
equivalences between unpointed CW-complexes. -/
def FreeLoopHomologyDetectsWeakEquiv : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [CWComplex (Set.univ : Set X)] [CWComplex (Set.univ : Set Y)] (f : C(X, Y)),
    (∀ n : ℕ, IsIso (integralSingularHomologyMap n f)) →
    (∀ n : ℕ, IsIso (integralSingularHomologyMap n (postcompMap Circle f))) →
    IsWeakHomotopyEquivalence f

/-- Question 2: integral homology together with integral homology of `X^K -> Y^K` for every finite
CW-complex `K` detects weak homotopy equivalences between unpointed CW-complexes. -/
def FiniteMappingHomologyDetectsWeakEquiv : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [CWComplex (Set.univ : Set X)] [CWComplex (Set.univ : Set Y)] (f : C(X, Y)),
    (∀ n : ℕ, IsIso (integralSingularHomologyMap n f)) →
    (∀ (K : Type u) [TopologicalSpace K] [T2Space K]
      [CWComplex (Set.univ : Set K)] [CWComplex.Finite (Set.univ : Set K)] (n : ℕ),
      IsIso (integralSingularHomologyMap n (postcompMap K f))) →
    IsWeakHomotopyEquivalence f

/-- Does a continuous map between unpointed CW-complexes inducing integral singular homology
isomorphisms on the spaces and on their free loop spaces (or moreover on all mapping spaces from
finite CW-complexes) have to be a weak homotopy equivalence? -/
theorem main :
    FreeLoopHomologyDetectsWeakEquiv.{u} ∨ FiniteMappingHomologyDetectsWeakEquiv.{u} := by
  sorry

end OMA.S_mo_358601
