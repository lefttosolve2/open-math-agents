import Mathlib

/-!
# Kirchhoff energy estimate from the Pohozaev and criticality identities

Zhisu Liu, Haijun Luo, and Jianjun Zhang, *Existence and multiplicity of
bound state solutions to a Kirchhoff type equation with a general nonlinearity*,
the coercive inequality following (3.12) in the proof of Lemma 3.5.
https://arxiv.org/abs/2102.13422

The real coordinates are the integrals in (3.10)–(3.12). The potential
and nonlinear inequalities are the integrated forms of (V4), (2.3),
and (f3). Eliminating the nonlinear energy between the identities gives
the uniform bound on the gradient and the power perturbation terms.
-/

namespace OMA.S_arxiv_2102_13422

theorem main :
    ∀ (a b lam μ p r cap : ℝ)
      (gradient potential radial primitive reaction power : ℝ),
    0 < a → 0 < b → 0 < lam → lam ≤ 1 → 2 < μ → μ ≤ p →
    max p 4 < r → r < 6 →
    0 ≤ radial → radial ≤ (μ - 2) / μ * potential →
    μ * primitive ≤ reaction →
    a / 2 * gradient + potential / 2 + b / 4 * gradient ^ 2 -
        primitive - lam / r * power ≤ cap →
    a * gradient + potential + b * gradient ^ 2 - reaction - lam * power = 0 →
    a / 2 * gradient + 3 / 2 * potential + radial / 2 + b / 2 * gradient ^ 2 -
        3 * (primitive + lam / r * power) = 0 →
    a * ((3 * μ - 2) / (2 * μ)) * gradient +
        b * ((μ - 2) / (2 * μ)) * gradient ^ 2 +
        lam * ((r - μ) / (μ * r)) * power ≤ 4 * cap := by
  sorry

end OMA.S_arxiv_2102_13422
