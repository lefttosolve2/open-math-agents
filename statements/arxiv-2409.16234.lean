import Mathlib

/-!
# Nonnegativity of a circuit polynomial on the positive orthant

Source: https://arxiv.org/abs/2409.16234, Example 2.1 together with its continuation after
Theorem 2.2 (May Cai, Matthias Himmelmann and Birte Ostermann, "Empirically Exploring the Space
of Monostationarity in Dual Phosphorylation")

The paper's worked example of a circuit polynomial is p(x, y) = x⁴y² + x² + y − c·x²y with one
real coefficient c. Its inner exponent (2, 1) is the barycentre of the three vertices
(4, 2), (2, 0), (0, 1) of the Newton polytope, so its circuit number is 3, and the paper concludes
that p is nonnegative on the positive orthant if and only if c ≤ 3.

Modelling notes: nonnegativity is on the open positive orthant x, y > 0, as in the paper's
Theorem 2.2. The paper assumes c ≠ 0 so that the inner term is present; the equivalence holds for
every real c, so that hypothesis is not needed and is omitted. Only this example is stated, not
the general circuit number criterion (Theorem 2.2).
-/

namespace OMA.S_arxiv_2409_16234

theorem main : ∀ c : ℝ,
    (∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 + y - c * x ^ 2 * y) ↔ c ≤ 3 := by
  sorry

end OMA.S_arxiv_2409_16234
