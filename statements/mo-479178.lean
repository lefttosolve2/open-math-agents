import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Set.Card

/-!
# Groups having exactly two non real-valued irreducible characters

Source: https://mathoverflow.net/questions/479178
Credit: @gawydion

Suppose a finite group `G` has exactly two conjugacy classes that are not self-inverse
(a conjugacy class is self-inverse if its elements are conjugate to their inverses).
Let `x ∈ G` lie in one of these two classes and suppose `x` has order 4. Let `χ` be a
non-real-valued ordinary irreducible complex character of `G`. The question asks whether
the real part of `χ(x)` must be 0.
-/

namespace OMA.S_mo_479178

/-- The set of conjugacy classes of `G` that are not self-inverse. -/
def nonSelfInverseClasses (G : Type) [Group G] : Set (ConjClasses G) :=
  {c : ConjClasses G | ∀ g : G, ConjClasses.mk g = c → ¬ IsConj g g⁻¹}

theorem main :
    ∀ (G : Type) [Group G] [Fintype G]
      (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) (x : G),
      (nonSelfInverseClasses G).ncard = 2 →
      ¬ IsConj x x⁻¹ →
      orderOf x = 4 →
      ρ.IsIrreducible →
      (∃ g : G, (ρ.character g).im ≠ 0) →
      (ρ.character x).re = 0 := by
  sorry

end OMA.S_mo_479178
