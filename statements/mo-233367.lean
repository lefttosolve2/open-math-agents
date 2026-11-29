import Mathlib

/-!
# Rational Diophantine tuples: the two explicit examples in the question

A set of non-zero rationals `{a_1, ..., a_m}` is a rational Diophantine `m`-tuple if `a_i a_j + 1`
is a rational square for all `i ≠ j`. The question gives two explicit extensions as examples:
starting from `a, b = 1/16, 17/4` it obtains `x_1, x_2 = 33/16, 105/16`, so that
`{1/16, 17/4, 33/16, 105/16}` is a (rational) Diophantine quadruple (found by Diophantus);
and starting from `a, b, c = 28/5, 55/16, 1683/80` it obtains `x_1, x_2 = 3/80, 1680`, so that
`{28/5, 55/16, 1683/80, 3/80, 1680}` is a Diophantine quintuple.

This file formalizes exactly these two statements (the sets have 4 and 5 distinct elements, all
non-zero, and every product of two distinct elements plus one is a square in `ℚ`). It does not
formalize the general extension criteria or the requested generalization to `m = 5`.

Source: https://mathoverflow.net/questions/233367
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_233367

/-- `S` is a rational Diophantine tuple: non-zero rationals with `a * b + 1` a square for `a ≠ b`. -/
def IsDiophantine (S : Finset ℚ) : Prop :=
  (∀ a ∈ S, a ≠ 0) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a * b + 1)

theorem main :
    (IsDiophantine {1/16, 17/4, 33/16, 105/16} ∧
      ({1/16, 17/4, 33/16, 105/16} : Finset ℚ).card = 4) ∧
    (IsDiophantine {28/5, 55/16, 1683/80, 3/80, 1680} ∧
      ({28/5, 55/16, 1683/80, 3/80, 1680} : Finset ℚ).card = 5) := by
  sorry

end OMA.S_mo_233367
