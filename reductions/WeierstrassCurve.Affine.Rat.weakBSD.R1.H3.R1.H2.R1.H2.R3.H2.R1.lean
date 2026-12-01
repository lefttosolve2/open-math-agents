import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R3.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R3.H2
-- Credit: @LiJiaHua1024

/-!
Splits the twisted analytic continuation and functional equation input for Weil's converse
theorem over `ℚ` into three disjoint arithmetic regimes by `j`-invariant:
- `H1`: extra-automorphism CM curves (`E.«j» = 0 ∨ E.«j» = 1728`), whose twisted L-functions
  arise from Hecke grossencharacters of `ℚ(√-3)` or `ℚ(i)`.
- `H2`: everywhere potentially good reduction curves (`E.«j».den = 1`) with `E.«j» ≠ 0` and
  `E.«j» ≠ 1728`.
- `H3`: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative
  reduction at some finite prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R3_H2_R1

/-- Twisted analytic continuation and functional equation for `E / ℚ` with `E.«j» = 0 ∨ E.«j» = 1728`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.«j» = 0 ∨ E.«j» = 1728) →
    ∃ (N : ℕ) (ε : ℂ), 0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      (∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
        (∃ B : ℝ, ∀ s : ℂ, s.«re» ∈ Set.Icc (0 : ℝ) 2 → ‖Λ s‖ ≤ B) ∧
        (∀ s : ℂ, 3 / 2 < s.«re» → Λ s = ((N : ℝ) : ℂ) ^ (s / 2) *
          (((2 * Real.«pi» : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s)) ∧
        ∀ s : ℂ, Λ s = ε * Λ (2 - s)) ∧
      ∀ (m : ℕ) [NeZero m], m.Prime → ¬ m ∣ N →
        ∃ Λ : DirichletCharacter ℂ m → ℂ → ℂ, ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
          Differentiable ℂ (Λ χ) ∧
          (∃ B : ℝ, ∀ s : ℂ, s.«re» ∈ Set.Icc (0 : ℝ) 2 → ‖Λ χ s‖ ≤ B) ∧
          (∀ s : ℂ, 3 / 2 < s.«re» → Λ χ s = (((N : ℝ) * (m : ℝ) ^ 2 : ℝ) : ℂ) ^ (s / 2) *
            (((2 * Real.«pi» : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
              LSeries (fun n : ℕ ↦ χ (n : ZMod m) * (E.LFunction n : ℂ)) s)) ∧
          ∀ s : ℂ, gaussSum χ⁻¹ ZMod.stdAddChar * Λ χ s =
            ε * χ (-(N : ZMod m)) * gaussSum χ ZMod.stdAddChar * Λ χ⁻¹ (2 - s)

/-- Twisted analytic continuation and functional equation for `E / ℚ` with integral `j`-invariant outside `{0, 1728}`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    E.«j» ≠ 0 →
    E.«j» ≠ 1728 →
    ∃ (N : ℕ) (ε : ℂ), 0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      (∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
        (∃ B : ℝ, ∀ s : ℂ, s.«re» ∈ Set.Icc (0 : ℝ) 2 → ‖Λ s‖ ≤ B) ∧
        (∀ s : ℂ, 3 / 2 < s.«re» → Λ s = ((N : ℝ) : ℂ) ^ (s / 2) *
          (((2 * Real.«pi» : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s)) ∧
        ∀ s : ℂ, Λ s = ε * Λ (2 - s)) ∧
      ∀ (m : ℕ) [NeZero m], m.Prime → ¬ m ∣ N →
        ∃ Λ : DirichletCharacter ℂ m → ℂ → ℂ, ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
          Differentiable ℂ (Λ χ) ∧
          (∃ B : ℝ, ∀ s : ℂ, s.«re» ∈ Set.Icc (0 : ℝ) 2 → ‖Λ χ s‖ ≤ B) ∧
          (∀ s : ℂ, 3 / 2 < s.«re» → Λ χ s = (((N : ℝ) * (m : ℝ) ^ 2 : ℝ) : ℂ) ^ (s / 2) *
            (((2 * Real.«pi» : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
              LSeries (fun n : ℕ ↦ χ (n : ZMod m) * (E.LFunction n : ℂ)) s)) ∧
          ∀ s : ℂ, gaussSum χ⁻¹ ZMod.stdAddChar * Λ χ s =
            ε * χ (-(N : ZMod m)) * gaussSum χ ZMod.stdAddChar * Λ χ⁻¹ (2 - s)

/-- Twisted analytic continuation and functional equation for `E / ℚ` with non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ∃ (N : ℕ) (ε : ℂ), 0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      (∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
        (∃ B : ℝ, ∀ s : ℂ, s.«re» ∈ Set.Icc (0 : ℝ) 2 → ‖Λ s‖ ≤ B) ∧
        (∀ s : ℂ, 3 / 2 < s.«re» → Λ s = ((N : ℝ) : ℂ) ^ (s / 2) *
          (((2 * Real.«pi» : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s)) ∧
        ∀ s : ℂ, Λ s = ε * Λ (2 - s)) ∧
      ∀ (m : ℕ) [NeZero m], m.Prime → ¬ m ∣ N →
        ∃ Λ : DirichletCharacter ℂ m → ℂ → ℂ, ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
          Differentiable ℂ (Λ χ) ∧
          (∃ B : ℝ, ∀ s : ℂ, s.«re» ∈ Set.Icc (0 : ℝ) 2 → ‖Λ χ s‖ ≤ B) ∧
          (∀ s : ℂ, 3 / 2 < s.«re» → Λ χ s = (((N : ℝ) * (m : ℝ) ^ 2 : ℝ) : ℂ) ^ (s / 2) *
            (((2 * Real.«pi» : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
              LSeries (fun n : ℕ ↦ χ (n : ZMod m) * (E.LFunction n : ℂ)) s)) ∧
          ∀ s : ℂ, gaussSum χ⁻¹ ZMod.stdAddChar * Λ χ s =
            ε * χ (-(N : ZMod m)) * gaussSum χ ZMod.stdAddChar * Λ χ⁻¹ (2 - s)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 h3 E _
  classical
  by_cases hj : E.«j».den = 1
  · by_cases hcm : E.«j» = 0 ∨ E.«j» = 1728
    · exact h1 E hcm
    · exact h2 E hj (fun h ↦ hcm (Or.inl h)) (fun h ↦ hcm (Or.inr h))
  · exact h3 E hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R3_H2_R1
