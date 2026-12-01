import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R1.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits odd Coates-Wiles central L-value vanishing for congruent number curves `y^2 = x^3 - n^2 * x`
with squarefree `n > 2` and `n % 8 = 1 ∨ n % 8 = 3` into the two residue classes modulo 8:
- `H1`: `n % 8 = 1`.
- `H2`: `n % 8 = 3`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H3_R2

/-- Odd Coates-Wiles central L-value vanishing for squarefree `n > 2` with `n % 8 = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 8 = 1 → 2 < n →
    {p : ℚ × ℚ | p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1}.Infinite →
    ∀ L : ℂ → ℂ,
    (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
      HasProd (fun p : Nat.Primes =>
        if p.val ∣ 2 * n then (1 : ℂ) else
          letI : NeZero p.val := ⟨p.«property».«ne_zero»⟩
          let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
            xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card
          let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
          (1 - (a : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s)) → L 1 = 0

/-- Odd Coates-Wiles central L-value vanishing for squarefree `n > 2` with `n % 8 = 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 8 = 3 → 2 < n →
    {p : ℚ × ℚ | p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1}.Infinite →
    ∀ L : ℂ → ℂ,
    (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
      HasProd (fun p : Nat.Primes =>
        if p.val ∣ 2 * n then (1 : ℂ) else
          letI : NeZero p.val := ⟨p.«property».«ne_zero»⟩
          let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
            xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card
          let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
          (1 - (a : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s)) → L 1 = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H3 := by
  intro h1 h2 n hsq hmod hgt hinf L hL
  rcases hmod with h1m | h3m
  · exact h1 n hsq h1m hgt hinf L hL
  · exact h2 n hsq h3m hgt hinf L hL

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H3_R2
