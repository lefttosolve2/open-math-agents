import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R1.H1
-- Credit: @LiJiaHua1024

/-! Split the combined Mordell-Weil finite generation and uniform positive bound
on `Nat.card Sha[2^n]` for an elliptic curve `E` over `ℚ` into three arithmetic
components:
H1: the Mordell-Weil theorem over `ℚ` (`Module.Finite ℤ E.Point`);
H2: a uniform positive upper bound on `Nat.card Sha[2^n]` for curves with a
    nontrivial rational 2-torsion point (where 2-isogeny descent applies);
H3: a uniform positive upper bound on `Nat.card Sha[2^n]` for curves with
    trivial rational 2-torsion (where full 2-descent applies). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R1_H1_R1

/-- Mordell-Weil finite generation of the rational point group `E(ℚ)`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Uniform positive bound on `Nat.card Sha[2^n]` for curves with nontrivial rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ C₁ : ℕ, 0 < C₁ ∧ ∀ n : ℕ, 0 < s n ∧ s n ≤ C₁

/-- Uniform positive bound on `Nat.card Sha[2^n]` for curves with trivial rational 2-torsion. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ C₁ : ℕ, 0 < C₁ ∧ ∀ n : ℕ, 0 < s n ∧ s n ≤ C₁

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R1.H1 := by
  intro hmw hTors hNoTors E _
  refine ⟨hmw E, ?_⟩
  by_cases h2 : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact hTors E h2
  · exact hNoTors E h2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R1_H1_R1
