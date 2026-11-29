import Mathlib

/-!
# Graeco-Latin hypercubes: the 2 x 2 case is impossible, orders 3, 5, 7 exist for n = 2

A Graeco-Latin hypercube of dimension `n` and order `k` is a map `f` from the cells
`(Fin n -> Fin k)` of the `n`-dimensional grid with `k` cells in each direction to ordered
tuples `(Fin n -> Fin k)` such that
* in every row in any direction (two cells that differ in exactly one coordinate `d`), the two
  tuples differ in every position, and
* every possible tuple occurs exactly once (`f` is bijective).

The question asks which Graeco-Latin hypercubes are impossible (the case `n = 2`, `k = 6` is the
36 officers problem). This formalizes only small cases: there is no Graeco-Latin hypercube of
dimension 2 and order 2, while for dimension 2 there are examples of order 3, 5 and 7. The
case `k = 6` and the classification are not formalized.

Source: https://mathoverflow.net/questions/171693

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_171693

/-- `f` is a Graeco-Latin hypercube of dimension `n` and order `k`. -/
def IsGL (n k : ℕ) (f : (Fin n → Fin k) → (Fin n → Fin k)) : Prop :=
  (∀ (d : Fin n) (c c' : Fin n → Fin k), (∀ e, e ≠ d → c e = c' e) → c d ≠ c' d →
      ∀ i, f c i ≠ f c' i) ∧ Function.Bijective f

theorem main : (¬ ∃ f, IsGL 2 2 f) ∧ (∃ f, IsGL 2 3 f) ∧ (∃ f, IsGL 2 5 f) ∧
    (∃ f, IsGL 2 7 f) := by sorry

end OMA.S_mo_171693
