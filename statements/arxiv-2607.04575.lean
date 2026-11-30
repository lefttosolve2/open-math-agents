import Mathlib

/-!
# Strauss and Fujita crossover for the Euler-Poisson-Darboux equation

Qianqian Li and Huicheng Yin, *Global existence of small data solutions to 3-D
semilinear Euler-Poisson-Darboux equations*, the crossover formula following
the Open question in Section 1.
https://arxiv.org/abs/2607.04575

In spatial dimension n and for positive damping μ, the critical exponent is the
larger of the shifted Strauss exponent and the Fujita exponent. The formula
identifies which exponent is larger on each side of the stated damping threshold.
-/

namespace OMA.S_arxiv_2607_04575

noncomputable def strauss (d : ℝ) : ℝ :=
  (d + 1 + Real.sqrt (d ^ 2 + 10 * d - 7)) / (2 * (d - 1))

noncomputable def fujita (n : ℝ) : ℝ := 1 + 2 / n

noncomputable def crossover (n : ℝ) : ℝ := (n ^ 2 + n + 2) / (n + 2)

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (μ : ℝ), 0 < μ →
    (μ ≤ crossover n → max (strauss (n + μ)) (fujita n) = strauss (n + μ)) ∧
    (crossover n ≤ μ → max (strauss (n + μ)) (fujita n) = fujita n) := by
  sorry

end OMA.S_arxiv_2607_04575
