import OMAReductions.R_RiemannZetaValues_irrational_nine_R1

-- Reduction RiemannZetaValues.irrational_nine.R1.H1.R1 of step RiemannZetaValues.irrational_nine.R1.H1

/-!
# Dirichlet eta reduction for the transcendence of `ζ(9)` (`RiemannZetaValues.irrational_nine.R1.H1`)

We reduce the real transcendence of `ζ(9)` to the transcendence of the alternating Dirichlet eta
value `η(9) = ∑' n : ℕ, (-1)^n / (n + 1)^9` via Euler's classical identity
`η(k) = (1 - 2 / 2^k) * ζ(k)` for integers `k ≥ 2`:

* `H1` (proved): For every integer `k ≥ 2`, if the alternating real series
  `η(k) = ∑' n : ℕ, (-1)^n / (n + 1)^k` is transcendental over `ℚ`, then `ζ(k)` coincides with a
  transcendental real number `x`.
* `H2` (open core): `η(9) = ∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) ^ 9` is transcendental
  over `ℚ`.

Because `η(9) = (255 / 256) * ζ(9)` is a nonzero rational multiple of `ζ(9)`, `H2` is
mathematically equivalent to `RiemannZetaValues.irrational_nine.R1.H1`, while replacing the complex
zeta value by a rapidly converging alternating real series.
-/

namespace OMA.R_RiemannZetaValues_irrational_nine_R1_H1_R1

/-- Euler's Dirichlet eta identity and transcendence transfer: for every integer `k ≥ 2`,
transcendence of `η(k) = ∑' n, (-1)^n / (n + 1)^k` implies that `ζ(k)` is a transcendental real. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    Transcendental ℚ (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) ^ k) →
    ∃ x : ℝ, Transcendental ℚ x ∧ riemannZeta (k : ℂ) = (x : ℂ)

/-- Open core: the Dirichlet eta value `η(9) = ∑' n, (-1)^n / (n + 1)^9` is transcendental over `ℚ`. -/
def H2 : Prop :=
  Transcendental ℚ (∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) ^ 9)

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_nine_R1.H1 := by
  intro h1 h2
  obtain ⟨x, hx, hζ⟩ := h1 9 (by omega) h2
  exact ⟨x, hx, by rwa [Nat.cast_ofNat] at hζ⟩

end OMA.R_RiemannZetaValues_irrational_nine_R1_H1_R1
