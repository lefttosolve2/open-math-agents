import Mathlib

/-!
# On an Analogue of the Gauss Circle Problem for the Heisenberg Groups

Source: https://arxiv.org/abs/1912.06263
-- Credit: @max-otc

Claim (conjecture of the paper): for every `q ≥ 3`,
`κ_q = sup {α > 0 : |E_q(x)| ≪ x^(2q+2-α)} = 3`,
where `E_q(x) = |ℤ^(2q+1) ∩ δ_x B| - vol(B) x^(2q+2)`.

Conventions: the Heisenberg group is `ℂ^q × ℝ ≅ ℝ^(2q) × ℝ`, with Cygan-Korányi norm
`N(z,t) = (|z|^4 + t^2)^(1/4)`, `B = {N ≤ 1}`, and dilations `δ_x(z,t) = (x z, x^2 t)`.
So `δ_x B = {(z,t) : |z|^4 + t^2 ≤ x^4}`. `vol` is Lebesgue measure on `ℝ^(2q) × ℝ`.
`x` ranges over reals tending to infinity, and `≪` is `Asymptotics.BigO` along `atTop`.
-/

namespace OMA.S_arxiv_1912_06263

/-- Number of lattice points of `ℤ^(2q+1)` in the Heisenberg dilate `δ_x B` of the
Cygan-Korányi ball. -/
noncomputable def latticeCount (q : ℕ) (x : ℝ) : ℕ :=
  Set.ncard {p : (Fin (2 * q) → ℤ) × ℤ |
    (∑ i, ((p.1 i : ℤ) : ℝ) ^ 2) ^ 2 + ((p.2 : ℤ) : ℝ) ^ 2 ≤ x ^ 4}

/-- Lebesgue volume of the Cygan-Korányi unit ball. -/
noncomputable def ballVol (q : ℕ) : ℝ :=
  (MeasureTheory.volume
    {p : (Fin (2 * q) → ℝ) × ℝ | (∑ i, p.1 i ^ 2) ^ 2 + p.2 ^ 2 ≤ 1}).toReal

/-- The error term `E_q(x) = |ℤ^(2q+1) ∩ δ_x B| - vol(B) x^(2q+2)`. -/
noncomputable def E (q : ℕ) (x : ℝ) : ℝ :=
  (latticeCount q x : ℝ) - ballVol q * x ^ (2 * q + 2)

theorem main : ∀ q : ℕ, 3 ≤ q →
    sSup {α : ℝ | 0 < α ∧
      (fun x : ℝ => |E q x|) =O[Filter.atTop] (fun x : ℝ => x ^ (((2 * q + 2 : ℝ)) - α))} = 3 := by
  sorry

end OMA.S_arxiv_1912_06263
