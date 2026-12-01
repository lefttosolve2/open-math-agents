import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the 2-descent lower bound on minimal short Weierstrass curves without rational 2-torsion
into the two real-component regimes determined by the sign of `4 * A ^ 3 + 27 * B ^ 2`:
- `H1`: `0 < 4 * A ^ 3 + 27 * B ^ 2` (negative discriminant, one real connected component).
- `H2`: `4 * A ^ 3 + 27 * B ^ 2 < 0` (positive discriminant, two real connected components).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H2_R1

open Filter Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology

/-- One real component (`0 < 4 * A ^ 3 + 27 * B ^ 2`): 2-descent lower bound at every lift depth. -/
def H1 : Prop :=
  ∀ A B : ℤ, 0 < 4 * A ^ 3 + 27 * B ^ 2 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).ker ⊓
      (nsmulAddMonoidHom (α := S) (2 ^ n)).range
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → ∀ n : ℕ, 2 ^ d ≤ q * Nat.card (T n)

/-- Two real components (`4 * A ^ 3 + 27 * B ^ 2 < 0`): 2-descent lower bound at every lift depth. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 < 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).ker ⊓
      (nsmulAddMonoidHom (α := S) (2 ^ n)).range
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → ∀ n : ℕ, 2 ^ d ≤ q * Nat.card (T n)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1.H2 := by
  intro h1 h2 A B hdisc hprim hroot
  rcases lt_or_gt_of_ne hdisc with hlt | hgt
  · exact h2 A B hlt hprim hroot
  · exact h1 A B hgt hprim hroot

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H2_R1
