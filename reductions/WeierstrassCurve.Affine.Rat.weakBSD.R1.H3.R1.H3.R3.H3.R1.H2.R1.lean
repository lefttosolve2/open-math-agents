import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the Taylor-order equality for a coefficient-matched weight-two cusp form
by algebraic rank `r = Module.finrank ℤ E.Point`:
- `H1`: algebraic rank zero (`r = 0`), central nonvanishing `L(f, 1) ≠ 0`.
- `H2`: algebraic rank one (`r = 1`), simple central zero `L(f, 1) = 0` and `L'(f, 1) ≠ 0`.
- `H3`: higher algebraic rank (`2 ≤ r`), vanishing of all derivatives of order `< r` at `s = 1`.
- `H4`: higher algebraic rank (`2 ≤ r`), nonvanishing of the `r`-th derivative at `s = 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R1_H2_R1

/-- Algebraic rank zero implies central nonvanishing `L(f, 1) ≠ 0`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    Module.finrank ℤ E.Point = 0 →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0

/-- Algebraic rank one implies a simple zero of `L(f, s)` at `s = 1`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    Module.finrank ℤ E.Point = 1 →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 ∧
      deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

/-- Higher algebraic rank (`2 ≤ r`): all derivatives of order `< r` vanish at `s = 1`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    2 ≤ Module.finrank ℤ E.Point →
    ∀ j < Module.finrank ℤ E.Point,
      iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0

/-- Higher algebraic rank (`2 ≤ r`): the `r`-th derivative does not vanish at `s = 1`. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    2 ≤ Module.finrank ℤ E.Point →
    iteratedDeriv (Module.finrank ℤ E.Point) (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R1.H2 := by
  intro h0 h1 hlow hnz E _ N _ f hmatch
  dsimp only
  by_cases hr2 : 2 ≤ Module.finrank ℤ E.Point
  · exact ⟨hlow E N f hmatch hr2, hnz E N f hmatch hr2⟩
  · by_cases hr0 : Module.finrank ℤ E.Point = 0
    · rw [hr0]
      refine ⟨fun j hj => by omega, ?_⟩
      rw [iteratedDeriv_zero]
      exact h0 E N f hmatch hr0
    · have hr1 : Module.finrank ℤ E.Point = 1 := by omega
      rw [hr1]
      obtain ⟨hz, hd⟩ := h1 E N f hmatch hr1
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [iteratedDeriv_zero]
        exact hz
      · rw [iteratedDeriv_one]
        exact hd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R1_H2_R1
