import FormalConjectures.Wikipedia.SparseRuler

open SparseRuler

-- Reduction SparseRuler.wichmann_conjecture.R1
-- Credit: @DiscoCharlie

namespace OMA.R_SparseRuler_wichmann_conjecture_R1

/--
Structural properties of every optimal sparse ruler $g$:
1. Reflection invariance: `IsOptimal g.reverse`;
2. Strict positivity of every segment: `∀ x ∈ g, 0 < x` (removing a zero gap preserves marks
   and length while strictly reducing the number of segments);
3. Quadratic difference-counting bound: $2 \cdot \operatorname{sum}(g) \le |g|(|g| + 1)$.
-/
def H1 : Prop :=
  ∀ g : List ℕ, IsOptimal g →
    IsOptimal g.reverse ∧ (∀ x ∈ g, 0 < x) ∧ 2 * g.sum ≤ g.length * (g.length + 1)

/--
Remaining open Wichmann conjecture restricted to positive-gap optimal rulers satisfying the
reflection-invariance and quadratic length bound.
-/
def H2 : Prop :=
  ∃ N : ℕ, ∀ g : List ℕ, IsOptimal g → IsOptimal g.reverse → (∀ x ∈ g, 0 < x) →
    2 * g.sum ≤ g.length * (g.length + 1) → N < g.sum →
    ∃ r s : ℕ, g = wichmannGaps r s ∨ g = (wichmannGaps r s).reverse

theorem main : H1 → H2 → type_of% @SparseRuler.wichmann_conjecture := by
  intro h1 h2
  obtain ⟨N, hN⟩ := h2
  refine ⟨N, fun g hg hgt => ?_⟩
  obtain ⟨hrev, hpos, hquad⟩ := h1 g hg
  exact hN g hg hrev hpos hquad hgt

end OMA.R_SparseRuler_wichmann_conjecture_R1
