import Mathlib

/-!
# System of quadratic inequations

Source: https://mathoverflow.net/questions/477815
Credit: @bufoproover

Fix strictly positive real parameters a₁, …, aₙ. For strictly positive real
variables x₁, …, xₙ, each sᵢ is computed by one of three prescribed equations:
sᵢ = aᵢ(xᵢ − xⱼxₖ), sᵢ = aᵢ(xᵢ − xⱼ), or sᵢ = aᵢ(xᵢ² − xⱼ).
All indices range from 1 to n, represented by `Fin n` with Lean indices
starting at zero. The negative-term indices j and k must differ from i,
but they may equal each other.

For each i, the sum of the sⱼ whose equations contain xᵢ in the negative
term must strictly exceed sᵢ. On the left, use 2sⱼ instead of sⱼ when
the negative term contains xᵢ², including when the two factors are both xᵢ.
On the right, use 2sᵢ instead of sᵢ when the positive term is xᵢ².
Every sᵢ must also be strictly positive.

Assume the directed graph with an edge from each row index to each of its
negative-term indices is strongly connected: every vertex can reach every
other vertex, allowing a path of length zero to itself. A repeated index
does not change reachability. Assume also that the inequalities are
consistent in isolation, meaning some strictly positive real tuple s
satisfies them without being required to satisfy the defining equations.

Does there always exist a strictly positive tuple x whose computed tuple s
is strictly positive and satisfies all the inequalities? The statement
below asserts that there does; it does not require realizing any particular
isolated solution.

For example, with all aᵢ equal to 1, the equations s₁ = x₁² − x₂,
s₂ = x₂ − x₃, and s₃ = x₃ − x₁x₂ give
s₁ + s₃ > s₂ > s₃ > 2s₁ > 0. An isolated solution is
(s₁, s₂, s₃) = (2, 6, 5), and a solution in the original variables is
(x₁, x₂, x₃) = (0.5, 0.234375, 0.171875).
-/

namespace OMA.S_mo_477815

open scoped BigOperators

abbrev OtherIndex {n : ℕ} (i : Fin n) := {j : Fin n // j ≠ i}

abbrev Row {n : ℕ} (i : Fin n) :=
  (OtherIndex i × OtherIndex i) ⊕ (OtherIndex i ⊕ OtherIndex i)

def negativeIndices {n : ℕ} {i : Fin n} (row : Row i) : List (Fin n) :=
  match row with
  | .inl (j, k) => [j.val, k.val]
  | .inr (.inl j) => [j.val]
  | .inr (.inr j) => [j.val]

def positiveDegree {n : ℕ} {i : Fin n} (row : Row i) : ℕ :=
  match row with
  | .inr (.inr _) => 2
  | _ => 1

def dependencyQuiver {n : ℕ} (rows : (i : Fin n) → Row i) : Quiver (Fin n) where
  Hom i j := PLift (j ∈ negativeIndices (rows i))

def satisfiesInequalities {n : ℕ} (rows : (i : Fin n) → Row i)
    (s : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, (positiveDegree (rows i) : ℝ) * s i <
    (∑ j : Fin n, ((negativeIndices (rows j)).count i : ℝ) * s j)

theorem main :
    ∀ (n : ℕ) (a : Fin n → ℝ) (rows : (i : Fin n) → Row i),
      (∀ i, 0 < a i) →
      @Quiver.IsStronglyConnected (Fin n) (dependencyQuiver rows) →
      (∃ s : Fin n → ℝ, (∀ i, 0 < s i) ∧ satisfiesInequalities rows s) →
      ∃ x s : Fin n → ℝ,
        (∀ i, 0 < x i) ∧
        (∀ i, 0 < s i) ∧
        (∀ i, s i = a i *
          (x i ^ positiveDegree (rows i) - ((negativeIndices (rows i)).map x).prod)) ∧
        satisfiesInequalities rows s := by
  sorry

end OMA.S_mo_477815
