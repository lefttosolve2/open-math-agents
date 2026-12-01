import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H1_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H1_R1_H3_R1
-- Credit: @LiJiaHua1024

/-!
Splits the agreement `ModularForm.L f s = E.LSeries s` on `Re(s) > 3/2` into three
independent inputs:
- `H1`: Hecke's Mellin-transform identity `ModularForm.L f s = E.LSeries s` on the
  far right half-plane `Re(s) > 2`.
- `H2`: holomorphicity of both `ModularForm.L f` and `E.LSeries` on `Re(s) > 3/2`.
- `H3`: identity theorem extending equality of holomorphic functions from `Re(s) > 2`
  to `Re(s) > 3/2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H1_R1_H3_R1

/-- Hecke Mellin-transform equality of the cusp-form and elliptic-curve L-series for `Re(s) > 2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ s : ℂ, 2 < s.«re» → ModularForm.L (two_pos : (0 : ℤ) < 2) f s = E.LSeries s

/-- Holomorphicity of the modular-form L-function and the Hasse-Weil L-series on `Re(s) > 3/2`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ s : ℂ, 3 / 2 < s.«re» → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s) →
    DifferentiableOn ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) {s : ℂ | 3 / 2 < s.«re»} ∧
      DifferentiableOn ℂ E.LSeries {s : ℂ | 3 / 2 < s.«re»}

/-- Identity theorem extending equality of holomorphic functions from `Re(s) > 2` to `Re(s) > 3/2`. -/
def H3 : Prop :=
  ∀ F G : ℂ → ℂ,
    DifferentiableOn ℂ F {s : ℂ | 3 / 2 < s.«re»} →
    DifferentiableOn ℂ G {s : ℂ | 3 / 2 < s.«re»} →
    (∀ s : ℂ, 2 < s.«re» → F s = G s) →
    ∀ s : ℂ, 3 / 2 < s.«re» → F s = G s

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H1_R1.H3 := by
  intro h1 h2 h3 E _ N _ f hf hsum s hs
  obtain ⟨hF, hG⟩ := h2 E N f hsum
  exact h3 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) E.LSeries hF hG (h1 E N f hf) s hs

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H1_R1_H3_R1
