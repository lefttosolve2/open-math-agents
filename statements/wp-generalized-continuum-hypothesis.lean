import Mathlib

-- Step wp-generalized-continuum-hypothesis: Wikipedia "Generalized continuum hypothesis"
-- (redirects to "Continuum hypothesis"). Credit: @mwhuss
-- The page states GCH is equivalent to: aleph_{a+1} = 2 ^ aleph_a for every ordinal a,
-- and (section "Implications of GCH for cardinal exponentiation") that GCH implies,
-- for all ordinals a b:
--   * aleph_a ^ aleph_b = aleph_{b+1}   when a <= b+1;
--   * aleph_a ^ aleph_b = aleph_a       when b+1 < a and aleph_b < cf (aleph_a);
--   * aleph_a ^ aleph_b = aleph_{a+1}   when b+1 < a and aleph_b >= cf (aleph_a).
-- main formalizes exactly that stated implication.

namespace OMA.S_wp_generalized_continuum_hypothesis
open Cardinal Ordinal

/-- GCH in the page's "Cantor's aleph hypothesis" form: for every ordinal `a`,
`aleph_{a+1} = 2 ^ aleph_a`. -/
def GCH : Prop := ∀ a : Ordinal.{0}, ℵ_ (a + 1) = 2 ^ ℵ_ a

/-- Cofinality of a cardinal, via the cofinality of its initial ordinal. -/
noncomputable def cfCard (κ : Cardinal.{0}) : Cardinal.{0} := κ.ord.cof

/-- Wikipedia ("Generalized continuum hypothesis", "Implications of GCH for cardinal
exponentiation"): GCH implies the values of `aleph_a ^ aleph_b` in all three cases. -/
theorem main :
    GCH →
    ∀ a b : Ordinal.{0},
      (a ≤ b + 1 → ℵ_ a ^ ℵ_ b = ℵ_ (b + 1)) ∧
        (b + 1 < a → cfCard (ℵ_ a) > ℵ_ b → ℵ_ a ^ ℵ_ b = ℵ_ a) ∧
        (b + 1 < a → cfCard (ℵ_ a) ≤ ℵ_ b → ℵ_ a ^ ℵ_ b = ℵ_ (a + 1)) := by
  sorry

end OMA.S_wp_generalized_continuum_hypothesis
