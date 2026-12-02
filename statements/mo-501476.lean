import Mathlib

/-!
# MathOverflow 501476: A calculation of an integral under restricted variations

Source: https://mathoverflow.net/questions/501476
Credit: @YevhenDiachenko0

The post reduces `|∇u_{S(E)}(0)|` (with `Δu = χ_{S(E)}`) to
`(1/(n C_n)) ∫_{ℝ^n} χ_{S(E)}(x) x_1 / |x|^n dx`, where `C_n` is the volume of the unit ball and
`S(E) = {x : |x|^n < x_1 A^{1/n-1} |E|^{1-1/n}, 0 ≤ x_1 ≤ A^{-1/n} |E|^{1/n}}`,
`A = π^{(n-1)/2} Γ((2n-1)/(2n-2)) / (n Γ(n²/(2n-2)))`. The paper states the value `Q_n |E|^{1/n}`
with the displayed `Q_n`; the asker claims this `Q_n` is wrong, since for `n = 2` a direct
computation gives `|E|^{1/2} / (2√π)` while the paper's formula gives `Q_2 = π^{3/2}/2`.
We state both parts of that claim: the value for `n = 2` is `m^{1/2}/(2√π)` for every `m = |E| > 0`,
and the paper's formula is not valid for all `n ≥ 2` and all `m > 0`. Only `|E|` enters `S(E)`, so
`|E|` is a real parameter `m > 0`; `ℝ^n` is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure.
-/

namespace OMA.S_mo_501476

open Real MeasureTheory

/-- First coordinate `x_1` of a point of `ℝ^n` (junk value `0` when `n = 0`). -/
noncomputable def x1 {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < n then x ⟨0, h⟩ else 0

/-- The constant `π^{(n-1)/2} Γ((2n-1)/(2n-2)) / (n Γ(n²/(2n-2)))` of the post. -/
noncomputable def A (n : ℕ) : ℝ :=
  π ^ (((n : ℝ) - 1) / 2) * Gamma ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 2)) /
    ((n : ℝ) * Gamma ((n : ℝ) ^ 2 / (2 * (n : ℝ) - 2)))

/-- The set `S(E)` of the post, for a set `E` of measure `|E| = m`. -/
noncomputable def S (n : ℕ) (m : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ ^ n < x1 x * A n ^ (1 / (n : ℝ) - 1) * m ^ (1 - 1 / (n : ℝ)) ∧ 0 ≤ x1 x ∧
    x1 x ≤ A n ^ (-(1 / (n : ℝ))) * m ^ (1 / (n : ℝ))}

/-- The volume `C_n = π^{n/2} / Γ(n/2 + 1)` of the unit ball of `ℝ^n`. -/
noncomputable def Cn (n : ℕ) : ℝ := π ^ ((n : ℝ) / 2) / Gamma ((n : ℝ) / 2 + 1)

/-- `|∇u_{χ_{S(E)}}(0)| = (1 / (n C_n)) ∫ χ_{S(E)}(x) x_1 / |x|^n dx`, as in the post. -/
noncomputable def gradAtZero (n : ℕ) (m : ℝ) : ℝ :=
  1 / ((n : ℝ) * Cn n) *
    ∫ x : EuclideanSpace ℝ (Fin n), (S n m).indicator (fun y => x1 y / ‖y‖ ^ n) x

/-- The constant `Q_n` of formula (1.7) of the paper. -/
noncomputable def Q (n : ℕ) : ℝ :=
  2 * π ^ ((n : ℝ) - 1 + 1 / (2 * (n : ℝ))) /
      ((n : ℝ) ^ (2 - 1 / (n : ℝ)) * Gamma ((n : ℝ) / 2)) *
    (Gamma ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 2)) /
      Gamma ((n : ℝ) ^ 2 / (2 * (n : ℝ) - 2))) ^ (1 - 1 / (n : ℝ))

theorem main :
    (∀ m : ℝ, 0 < m → gradAtZero 2 m = m ^ (1 / 2 : ℝ) / (2 * √π)) ∧
    ¬ (∀ n : ℕ, 2 ≤ n → ∀ m : ℝ, 0 < m → gradAtZero n m = Q n * m ^ (1 / (n : ℝ))) := by
  sorry

end OMA.S_mo_501476
