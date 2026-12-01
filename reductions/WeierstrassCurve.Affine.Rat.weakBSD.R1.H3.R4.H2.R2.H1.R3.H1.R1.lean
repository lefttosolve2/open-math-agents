import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3_H1_R1
-- Credit: @LiJiaHua1024

/-!
Splits finiteness of the first rational point quotient and the 2-torsion of the
Tate-Shafarevich group for minimal short-Weierstrass models without rational 2-torsion
into two independent finiteness inputs:
- `H1`: weak Mordell-Weil finiteness of `W.Point ⧸ 2 W.Point`.
- `H2`: finiteness of the 2-torsion subgroup `Ш(W)[2]`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3_H1_R1

/-- Weak Mordell-Weil finiteness of the mod-2 rational point quotient. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    Finite (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)

/-- Finiteness of the 2-torsion subgroup of the Tate-Shafarevich group. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    let S := W.tateShafarevich
    Finite (nsmulAddMonoidHom (α := S) 2).«ker»

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3.H1 := by
  intro hmw hsha A B hdisc hprim hroot W S
  exact ⟨hmw A B hdisc hprim hroot, hsha A B hdisc hprim hroot⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3_H1_R1
