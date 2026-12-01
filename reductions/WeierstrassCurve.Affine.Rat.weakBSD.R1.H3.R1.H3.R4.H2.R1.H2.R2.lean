import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H2_R2
-- Credit: @LiJiaHua1024

/-!
Separates the completed functional equation with dyadic descent sign into two
independent inputs:
- `H1`: existence of an analytic nonvanishing completion factor `u` at `s = 1`
  making `u * F` satisfy a functional equation with some sign `(-1)^w`.
- `H2`: parity agreement between any such functional-equation sign exponent `w`
  and the dyadic descent exponent `r`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H2_R2

open scoped Topology

/-- Existence of a local analytic completion of the L-function with a reflection sign. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    ∃ (w : ℕ) (u : ℂ → ℂ), AnalyticAt ℂ u 1 ∧ u 1 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), (u * F) (2 - z) = (-1 : ℂ) ^ w * (u * F) z

/-- The reflection sign parity of any local analytic completion matches the dyadic descent exponent. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let r := Nat.log 2 (Nat.card (E.Point ⧸ U) * Nat.card V)
    let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    ∀ (w : ℕ) (u : ℂ → ℂ), AnalyticAt ℂ u 1 → u 1 ≠ 0 →
      (∀ᶠ z in 𝓝 (1 : ℂ), (u * F) (2 - z) = (-1 : ℂ) ^ w * (u * F) z) →
      w % 2 = r % 2

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1.H2 := by
  intro h1 h2 E _ N _ f hc U V r F
  obtain ⟨w, u, hu, hu1, hfe⟩ := h1 E N f hc
  have hpar : w % 2 = r % 2 := h2 E N f hc w u hu hu1 hfe
  have hsign : (-1 : ℂ) ^ w = (-1 : ℂ) ^ r := by
    rw [neg_one_pow_eq_pow_mod_two w, neg_one_pow_eq_pow_mod_two r, hpar]
  refine ⟨u, hu, hu1, ?_⟩
  filter_upwards [hfe] with z hz
  rw [hz, hsign]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H2_R2
