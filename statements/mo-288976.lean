import Mathlib

/-!
# Question about the term $\sum_{ \rho} \frac{X^{\rho}}{\rho}$ in the explicit formula of $\sum_{n \leq X} \Lambda(n) \chi(n)$

Source: https://mathoverflow.net/questions/288976
Credit: @SirMacke

Let `χ` be a primitive Dirichlet character mod `q` and let `ρ` run over the non-trivial zeros of
`L(s, χ)` (the zeros in the critical strip `0 < re s < 1`, counted with multiplicity, as in the
explicit formula). Take `T = X^a` with `0 < a < 1`. The explicit formula gives
`|∑_{|Im ρ| ≤ T} X^ρ / ρ| ≪ X`; the question asks whether the bound still holds with the absolute
value inside the sum:
  `∑_{|Im ρ| ≤ T} |X^ρ / ρ| ≪ X`.
The asker expects "yes"; we state that (a disproof answers "no").

Reading of `≪`: as in the source, `q`, `χ` and `a` are fixed and the implied constant may depend
on them; the bound is for all `X ≥ 2` (equivalently, for all large `X`, since the left side is
bounded for `X` in a compact range).
-/

namespace OMA.S_mo_288976

/-- The non-trivial zeros `ρ` of `L(s, χ)` (with `0 < re ρ < 1`) with `|Im ρ| ≤ T`. -/
def zerosUpTo {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}

/-- `∑_{|Im ρ| ≤ T} |X^ρ / ρ|`, each zero counted with its multiplicity. -/
noncomputable def absSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X T : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ zerosUpTo χ T,
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * ‖(X : ℂ) ^ ρ / ρ‖

/-- For a primitive `χ` mod `q` and `0 < a < 1`, `∑_{|Im ρ| ≤ X^a} |X^ρ / ρ| ≪ X`. -/
theorem main : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ a : ℝ, 0 < a → a < 1 →
      ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → absSum χ X (X ^ a) ≤ C * X := by
  sorry

end OMA.S_mo_288976
