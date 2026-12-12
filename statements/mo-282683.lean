import Mathlib

/-!
# Non-Boolean Eulerian interval of finite groups

Source: https://mathoverflow.net/questions/282683
-- Credit: @max-otc

The source proves that an Eulerian subgroup lattice is Boolean, and closes with the question:
is there a non-Boolean Eulerian interval of finite groups? The face lattice `P_4` of the
square, the smallest non-Boolean Eulerian lattice, is discussed there as the first candidate
(any `[H, G]` isomorphic to it has `|G : H| ≥ 135` and `|G| ≥ 512`), but the question is
about every non-Boolean Eulerian lattice, for example those of Aschbacher and Shareshian.
An earlier version of this file asked only about `P_4`; see review issue #171596.

Claim formalised: there exist a finite group `G` and a subgroup `H ≤ G` such that the
interval `[H, G]` of the subgroup lattice of `G` is Eulerian and not Boolean.

Conventions: the interval `[H, G]` is `Set.Icc H ⊤` in the lattice of subgroups of `G`.
A finite poset with least and greatest elements is Eulerian when it is graded (a rank
function increases by exactly one along every cover) and every interval `[a, b]` with
`a < b` has as many elements of even rank as of odd rank; this is the condition
`μ(a, b) = (-1) ^ (ρ b - ρ a)` on the Möbius function. Boolean means order-isomorphic to the
lattice of all subsets of a finite set.
-/

namespace OMA.S_mo_282683

/-- A finite bounded poset is Eulerian: graded by `ρ`, and every nontrivial interval has as
many elements of even rank as of odd rank. -/
def IsEulerian (L : Type*) [PartialOrder L] : Prop :=
  ∃ ρ : L → ℕ, (∀ a b : L, a ⋖ b → ρ b = ρ a + 1) ∧
    ∀ a b : L, a < b →
      {x : L | a ≤ x ∧ x ≤ b ∧ Even (ρ x)}.ncard = {x : L | a ≤ x ∧ x ≤ b ∧ Odd (ρ x)}.ncard

/-- A finite Boolean lattice: the subsets of `Fin n`, ordered by inclusion. -/
def IsBoolean (L : Type*) [PartialOrder L] : Prop :=
  ∃ n : ℕ, Nonempty (L ≃o Set (Fin n))

theorem main :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      IsEulerian (Set.Icc H (⊤ : Subgroup G)) ∧ ¬ IsBoolean (Set.Icc H (⊤ : Subgroup G)) := by
  sorry

end OMA.S_mo_282683
