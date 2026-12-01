import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H1_R2
-- Credit: @LiJiaHua1024

/-!
Separates the eventual upper bound on the sampled descent-L-value product into two
independent arithmetic and analytic components:
- `H1`: eventual uniform boundedness of the 2-primary torsion orders of the
  Tate-Shafarevich group `Sha(E/Q)[2^n]`.
- `H2`: eventual upper bound on the Mordell-Weil 2-descent factor times the sampled
  dyadic L-value, decoupled from `Sha(E/Q)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H1_R2

open Filter

/-- Eventual uniform upper bound on the 2-power torsion orders of `Sha(E/Q)`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ S : ℕ, ∀ᶠ n in atTop,
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} ≤ S

/-- Eventual upper bound on the Mordell-Weil 2-descent factor times the sampled L-value. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    let v (n : ℕ) := ‖L (1 + (((1 / 2 : ℝ) ^ n : ℝ) : ℂ))‖
    ∃ U : ℝ, ∀ᶠ n in atTop, ((D ^ n : ℕ) : ℝ) * v n ≤ U * ((T ^ n : ℕ) : ℝ)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2.H1 := by
  intro h1 h2 E _ N _ f hc D T s L v
  obtain ⟨S, hS⟩ := h1 E
  obtain ⟨U, hU⟩ := h2 E N f hc
  refine ⟨(S : ℝ) * U, ?_⟩
  filter_upwards [hS, hU] with n hSn hUn
  have hSnR : (s n : ℝ) ≤ (S : ℝ) := by exact_mod_cast hSn
  have hv0 : 0 ≤ v n := norm_nonneg (L (1 + (((1 / 2 : ℝ) ^ n : ℝ) : ℂ)))
  have hD0 : (0 : ℝ) ≤ ((D ^ n : ℕ) : ℝ) := Nat.cast_nonneg (D ^ n)
  have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have hmul : ((D ^ n * s n : ℕ) : ℝ) * v n = (s n : ℝ) * (((D ^ n : ℕ) : ℝ) * v n) := by
    push_cast
    ring
  rw [hmul]
  calc (s n : ℝ) * (((D ^ n : ℕ) : ℝ) * v n)
      ≤ (S : ℝ) * (((D ^ n : ℕ) : ℝ) * v n) :=
        mul_le_mul_of_nonneg_right hSnR (mul_nonneg hD0 hv0)
    _ ≤ (S : ℝ) * (U * ((T ^ n : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hUn hS0
    _ = (S : ℝ) * U * ((T ^ n : ℕ) : ℝ) := by ring

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H1_R2
