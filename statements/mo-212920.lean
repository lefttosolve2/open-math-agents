import Mathlib

/-!
# Pullbacks along Dold fibrations

MathOverflow 212920, Is a pullback along a Dold fibration a homotopy pullback?
https://mathoverflow.net/questions/212920

The constant-path comparison from the strict pullback to the mapping-path
pullback is a homotopy equivalence. This answers the ordinary homotopy
equivalence question and implies the weak homotopy equivalence as well.
The Dold condition uses weak covering homotopy lifting with a delay on
the first half of the interval.
-/

namespace OMA.S_mo_212920

open unitInterval

universe u

variable {E A B : Type u} [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace B]

noncomputable def delay : C(I, I) where
  toFun t := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  continuous_toFun := by fun_prop

def IsDold (p : C(E, B)) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (g : C(X, E)) (H : C(I × X, B)),
    (∀ x, H (0, x) = p (g x)) →
    ∃ L : C(I × X, E), (∀ x, L (0, x) = g x) ∧
      ∀ t x, p (L (t, x)) = H (delay t, x)

abbrev StrictPullback (p : C(E, B)) (f : C(A, B)) :=
  {z : E × A // p z.1 = f z.2}

abbrev PathPullback (p : C(E, B)) (f : C(A, B)) :=
  {z : E × A × C(I, B) // z.2.2 0 = p z.1 ∧ z.2.2 1 = f z.2.1}

def comparison (p : C(E, B)) (f : C(A, B)) :
    C(StrictPullback p f, PathPullback p f) where
  toFun z := ⟨(z.1.1, z.1.2, ContinuousMap.const I (p z.1.1)), rfl, z.2⟩
  continuous_toFun := by fun_prop

theorem main :
    ∀ (E A B : Type u) [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace B]
      (p : C(E, B)) (f : C(A, B)), IsDold p →
    ∃ r : C(PathPullback p f, StrictPullback p f),
      (r.comp (comparison p f)).Homotopic (ContinuousMap.id _) ∧
        ((comparison p f).comp r).Homotopic (ContinuousMap.id _) := by
  sorry

end OMA.S_mo_212920
