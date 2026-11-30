import Mathlib

/-!
# Static wormhole kink and its translational mode

Piotr Bizoń, Jacek Jendrej, and Maciej Maliborski, *Multisoliton solutions
for equivariant wave maps on a 2+1 dimensional wormhole*, Section 2,
the kink of (9) solving the static equation (6), and identity (11).
https://arxiv.org/abs/2410.02020

Every translate of the explicit kink solves the static wave-map equation
and connects 0 to π. The negative derivative with respect to the translation
parameter is the inverse-hyperbolic-cosine profile in (11).
-/

namespace OMA.S_arxiv_2410_02020

open Filter Topology

noncomputable def kink (k : ℕ) (c x : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp ((k : ℝ) * (x - c)))

theorem main : ∀ (k : ℕ) (hk : 0 < k) (c : ℝ),
    (∀ x, deriv (deriv (kink k c)) x =
      (k : ℝ) ^ 2 / 2 * Real.sin (2 * kink k c x)) ∧
    Tendsto (kink k c) atBot (𝓝 0) ∧
    Tendsto (kink k c) atTop (𝓝 Real.pi) ∧
    (∀ x, -deriv (fun s => kink k s x) c =
      (k : ℝ) / Real.cosh ((k : ℝ) * (x - c))) := by
  sorry

end OMA.S_arxiv_2410_02020
