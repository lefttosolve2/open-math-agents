import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the even Coates-Wiles theorem for congruent-number curves `y^2 = x^3 - n^2 * x` with
squarefree `n = 2 mod 8` into two disjoint residue classes modulo 16 (`n = 2 * m` with
`m = 1 mod 4` versus `m = 3 mod 4`), corresponding to the two signs of the quadratic twist
character on the odd part `m`:
- `H1`: `n % 16 = 2` (`m = 1 mod 4`).
- `H2`: `n % 16 = 10` (`m = 3 mod 4`).
-/

open scoped BigOperators

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H2_R1

/-- Even Coates-Wiles central vanishing for squarefree `n` with `n % 16 = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 16 = 2 →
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

/-- Even Coates-Wiles central vanishing for squarefree `n` with `n % 16 = 10`. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 16 = 10 →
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

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro h2 h10 n hsq hmod hinf L hL
  have h16 : n % 16 = 2 ∨ n % 16 = 10 := by omega
  rcases h16 with h | h
  · exact h2 n hsq h hinf L hL
  · exact h10 n hsq h hinf L hL

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H2_R1
