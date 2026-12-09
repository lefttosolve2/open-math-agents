import Mathlib

/-!
# Solve Huber's M-Estimation using quadratic programming

Source: https://mathoverflow.net/questions/291959
Credit: @SirMacke

Huber's M-estimate solves `minimize_x ρ(b - A x) + α |x|`, with
`ρ(t) = t² / (2γ)` if `|t| < γ` and `ρ(t) = |t| - γ/2` if `|t| ≥ γ`. The source rewrites it as
the quadratic program
  `minimize_{x⁺, x⁻, p, q}  (1/(2γ)) pᵀp + eᵀ(q - (γ/2) e) + α (x⁺ + x⁻)`
  subject to `-p - q ≤ b - [A  -A] [x⁺; x⁻] ≤ p + q`, `0 ≤ p ≤ γ e`, `q ≥ 0`, `x⁺ ≥ 0`, `x⁻ ≥ 0`,
with `x = x⁺ - x⁻`. The (implicit) question is whether this quadratic program solves Huber's
problem.

Formalization notes:
* `ρ` and `|·|` act componentwise and are summed (`ρ(r) = ∑ᵢ ρ(rᵢ)`, `|x| = ∑ⱼ |xⱼ|`, and
  `α (x⁺ + x⁻)` means `α eᵀ(x⁺ + x⁻)`), as usual for these objectives.
* `γ > 0` (needed for `ρ`) and `α ≥ 0` (a penalty weight; for `α < 0` the program is unbounded).
* "The quadratic program solves Huber's problem" is stated as: `x` minimizes the Huber objective
  if and only if `x = x⁺ - x⁻` for some minimizer `(x⁺, x⁻, p, q)` of the quadratic program.
  (The constant `-(γ/2) eᵀe` in the source's objective does not change the minimizers.)
-/

namespace OMA.S_mo_291959

open Matrix

/-- Huber's function `ρ`. -/
noncomputable def huber (γ t : ℝ) : ℝ :=
  if |t| < γ then t ^ 2 / (2 * γ) else |t| - γ / 2

/-- The Huber objective `ρ(b - A x) + α |x|`. -/
noncomputable def huberObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (γ α : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, huber γ ((b - A *ᵥ x) i)) + α * ∑ j, |x j|

/-- The constraints of the quadratic program. -/
def qpFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (γ : ℝ)
    (xp xm : Fin n → ℝ) (p q : Fin m → ℝ) : Prop :=
  (∀ i, -p i - q i ≤ (b - A *ᵥ (xp - xm)) i ∧ (b - A *ᵥ (xp - xm)) i ≤ p i + q i) ∧
  (∀ i, 0 ≤ p i ∧ p i ≤ γ) ∧ (∀ i, 0 ≤ q i) ∧ (∀ j, 0 ≤ xp j) ∧ (∀ j, 0 ≤ xm j)

/-- The objective of the quadratic program. -/
noncomputable def qpObj {m n : ℕ} (γ α : ℝ) (xp xm : Fin n → ℝ) (p q : Fin m → ℝ) : ℝ :=
  (1 / (2 * γ)) * (∑ i, p i * p i) + (∑ i, (q i - γ / 2)) + α * ∑ j, (xp j + xm j)

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (γ α : ℝ),
    0 < γ → 0 ≤ α → ∀ x : Fin n → ℝ,
      (∀ y, huberObj A b γ α x ≤ huberObj A b γ α y) ↔
        ∃ xp xm p q, x = xp - xm ∧ qpFeasible A b γ xp xm p q ∧
          ∀ xp' xm' p' q', qpFeasible A b γ xp' xm' p' q' →
            qpObj γ α xp xm p q ≤ qpObj γ α xp' xm' p' q' := by
  sorry

end OMA.S_mo_291959
