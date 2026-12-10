import Mathlib

/-!
# Analytic Tetration and Natural Rates of Growth

Source: https://mathoverflow.net/questions/281619
Credit: @moopmopper

The source recalls that the standard analytic tetration `F` is the unique analytic function
defined everywhere on `ℂ` except on the ray from `-2` to `-∞` such that `F(0) = 1`,
`F(conj z) = conj (F z)`, `F(z + 1) = exp (F z)` and `lim_{y → ∞} F(x + i y) = L_e` (the fixed point
of the logarithm in the upper half-plane). Its main question, whether `F` has a natural growth
rate, is informal (the notion of a natural growth rate is never defined) and is not formalized.
The source then asks one precise question, which is formalized here:

  Is `F` the unique analytic function defined everywhere on `ℂ` except on the ray from `-2` to
  `-∞` such that `F(0) = 1`, `F(conj z) = conj (F z)` and `F(z + 1) = exp (F z)`?

that is, can the limit condition be dropped. It is stated in the positive form asked: any two
functions with these three properties coincide on their domain. Since the standard tetration has
these properties, this is exactly the uniqueness of `F` among such functions; a disproof is a
second such function.

Conventions:
* The domain is `slitDom = ℂ \ (-∞, -2]`, the complement of the real ray `{z | z.im = 0 ∧ z.re ≤ -2}`;
  it is open and closed under `z ↦ z + 1` and under conjugation, so the identities are required
  for all `z` in it.
* Analytic means `AnalyticOnNhd ℂ G slitDom` (complex analytic at every point of the open set).
* Conjugation is `starRingEnd ℂ`.
-/

-- Credit: @moopmopper

namespace OMA.S_mo_281619

/-- `ℂ` minus the real ray from `-2` to `-∞`. -/
def slitDom : Set ℂ := {z | ¬ (z.im = 0 ∧ z.re ≤ -2)}

/-- The three properties of the question: analytic on `slitDom`, `G 0 = 1`, symmetric under
conjugation, and `G (z + 1) = exp (G z)`. -/
def TetrationLike (G : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ G slitDom ∧ G 0 = 1 ∧
    (∀ z ∈ slitDom, G (starRingEnd ℂ z) = starRingEnd ℂ (G z)) ∧
    (∀ z ∈ slitDom, G (z + 1) = Complex.exp (G z))

/-- The uniqueness question of the source, positive form: any two functions with the three
properties agree on `ℂ \ (-∞, -2]`. -/
theorem main : ∀ G H : ℂ → ℂ, TetrationLike G → TetrationLike H → Set.EqOn G H slitDom := by
  sorry

end OMA.S_mo_281619
