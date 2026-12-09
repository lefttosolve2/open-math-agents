import Mathlib

/-!
# Maximizing the number of supported extreme points in a simplex

Source: https://mathoverflow.net/questions/298732 (Yi-Hsuan Lin).
Credit: @deepqntm

The simplex in positive dimension `n` consists of vectors with nonnegative coordinates and
coordinate sum at most one. A polytope is a finite convex hull in that simplex. The input is a
finite set of pairs of a polytope and a specified extreme point. The admissible objectives
are continuous on the simplex, nonconstant there, constant along segments joining equal
values, and strictly intermediate along open segments joining unequal values. A pair is
supported when its marked point is a maximizer, with ties allowed.

The equivalence gives the proposed geometric criterion in the post for supporting at least
`K` pairs. Testing all `K` determines the requested maximum. An affine hyperplane is given
by a nonzero linear functional and a level, with the polytope on the closed lower side.
Selected pairs at a shared level may use the same section. For distinct levels every point
of either section in the simplex must be strictly on the prescribed side of the other,
so these sections are disjoint and ordered. Grouping by level keeps ties in the objective
formulation, including pairs with the same marked point.
-/

namespace OMA.S_mo_298732

abbrev Space (n : ℕ) := Fin n → ℝ

abbrev MarkedPolytope (n : ℕ) := Space n × Set (Space n)

def simplex (n : ℕ) : Set (Space n) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1}

def Admissible {n : ℕ} (f : Space n → ℝ) : Prop :=
  ContinuousOn f (simplex n) ∧
    (∃ x ∈ simplex n, ∃ y ∈ simplex n, f x ≠ f y) ∧
    ∀ x ∈ simplex n, ∀ y ∈ simplex n, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (f x = f y → f (t • x + (1 - t) • y) = f x) ∧
        (f y < f x → f (t • x + (1 - t) • y) < f x)

def OrderedSupportingSections {n : ℕ} (S : Finset (MarkedPolytope n)) : Prop :=
  ∃ (m : ℕ) (level : S → Fin m) (a : Fin m → Space n →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
    Function.Surjective level ∧ (∀ i, a i ≠ 0) ∧
      (∀ p : S, a (level p) p.val.1 = b (level p) ∧
        ∀ x ∈ p.val.2, a (level p) x ≤ b (level p)) ∧
      ∀ i j, i < j →
        (∀ x ∈ simplex n, a i x = b i → a j x < b j) ∧
          (∀ x ∈ simplex n, a j x = b j → b i < a i x)

theorem main :
    ∀ (n K : ℕ) (data : Finset (MarkedPolytope n)),
      0 < n →
      (∀ p ∈ data, (∃ vertices : Finset (Space n), p.2 = convexHull ℝ (vertices : Set (Space n))) ∧
        p.2 ⊆ simplex n ∧ p.1 ∈ p.2.extremePoints ℝ) →
      ((∃ (f : Space n → ℝ) (S : Finset (MarkedPolytope n)),
          Admissible f ∧ S ⊆ data ∧ S.card = K ∧ ∀ p ∈ S, ∀ x ∈ p.2, f x ≤ f p.1) ↔
        ∃ S : Finset (MarkedPolytope n), S ⊆ data ∧ S.card = K ∧ OrderedSupportingSections S) := by
  sorry

end OMA.S_mo_298732
