import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H3.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H3.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the parity-restricted Taylor-derivative vanishing test by the global root number `ε ∈ {1, -1}`
of the completed L-function `(U * L)` at the central point `s = 1`:
- `H1`: even functional equation (`ε = 1`), testing even-order Taylor derivatives.
- `H2`: odd functional equation (`ε = -1`), testing odd-order Taylor derivatives.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H3_R1_H2_R1

open Filter
open scoped Topology

/-- Even root number (`ε = 1`): vanishing of even-order completed Taylor derivatives up to the descent log bound. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    ∀ N : ℕ, 0 < N →
      let U := fun s : ℂ => Complex.exp (s * (Real.log (Real.sqrt N / (2 * Real.pi)) : ℂ)) * Complex.Gamma s
      (∀ᶠ s : ℂ in 𝓝 1, (U * L) (2 - s) = (1 : ℂ) * (U * L) s) →
      let X := fun n : ℕ =>
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range) *
          Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ m, 0 < X m ∧ ∀ k < Nat.log 2 (X (m + 1) / X m),
        (-1 : ℂ) ^ k = (1 : ℂ) → iteratedDeriv k (U * L) 1 = 0

/-- Odd root number (`ε = -1`): vanishing of odd-order completed Taylor derivatives up to the descent log bound. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    ∀ N : ℕ, 0 < N →
      let U := fun s : ℂ => Complex.exp (s * (Real.log (Real.sqrt N / (2 * Real.pi)) : ℂ)) * Complex.Gamma s
      (∀ᶠ s : ℂ in 𝓝 1, (U * L) (2 - s) = (-1 : ℂ) * (U * L) s) →
      let X := fun n : ℕ =>
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range) *
          Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ m, 0 < X m ∧ ∀ k < Nat.log 2 (X (m + 1) / X m),
        (-1 : ℂ) ^ k = (-1 : ℂ) → iteratedDeriv k (U * L) 1 = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H3_R1.H2 := by
  intro h1 h2 E _ L hL N hN ε hε
  rcases hε with rfl | rfl
  · exact h1 E L hL N hN
  · exact h2 E L hL N hN

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H3_R1_H2_R1
