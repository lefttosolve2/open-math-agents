import Mathlib

/-!
# Closed forms for the exponents in the coupled blow-up iteration

Alessandro Palmieri, *A note on a conjecture for the critical curve of a weakly coupled system
of semilinear wave equations with scale-invariant lower order terms*, equations (35), (36), and (39).
https://arxiv.org/abs/1812.06588

The four exponents obey two coupled affine recurrences. At each odd index
they have the geometric closed forms below, with Lean index zero denoting the paper's index one.
-/

namespace OMA.S_arxiv_1812_06588

theorem main : ∀ (n r ρ p q : ℝ) (_hp : 1 < p) (_hq : 1 < q)
    (a α b β : ℕ → ℝ)
    (_ha : ∀ j, a (j + 1) = r + 1 + n * (p - 1) + α j * p)
    (_hα : ∀ j, α (j + 1) = ρ + 1 + n * (q - 1) + a j * q)
    (_hb : ∀ j, b (j + 1) = r + 3 + β j * p)
    (_hβ : ∀ j, β (j + 1) = ρ + 3 + b j * q),
    let A := r + 1 - n + (ρ + 1) * p + n * p * q
    let A' := ρ + 1 - n + (r + 1) * q + n * p * q
    let B := r + 3 + (ρ + 3) * p
    let B' := ρ + 3 + (r + 3) * q
    ∀ k : ℕ,
      a (2 * k) = (A / (p * q - 1) + a 0) * (p * q) ^ k - A / (p * q - 1) ∧
      α (2 * k) = (A' / (p * q - 1) + α 0) * (p * q) ^ k - A' / (p * q - 1) ∧
      b (2 * k) = (B / (p * q - 1) + b 0) * (p * q) ^ k - B / (p * q - 1) ∧
      β (2 * k) = (B' / (p * q - 1) + β 0) * (p * q) ^ k - B' / (p * q - 1) := by
  sorry

end OMA.S_arxiv_1812_06588
