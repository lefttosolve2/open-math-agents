import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R3.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R3.H3
-- Credit: @LiJiaHua1024

/-!
Splits the 2-primary Selmer corank upper bound `r + c ≤ a + 1` by the analytic
Taylor order `a` of `L(f, s)` at `s = 1`:
- `H1`: analytic rank zero (`a = 0`, i.e., `L(f, 1) ≠ 0`), giving `r + c ≤ 1`.
- `H2`: analytic rank one (`a = 1`, i.e., `L(f, 1) = 0` and `L'(f, 1) ≠ 0`), giving `r + c ≤ 2`.
- `H3`: higher analytic rank (`2 ≤ a`), giving `r + c ≤ a + 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3_H3_R1

/-- Analytic rank zero (`L(f, 1) ≠ 0`) implies `r + c ≤ 1`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).«ker»
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ r c m : ℕ,
      ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
      0 < T → D = 2 ^ r * T →
      (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) →
      r + c ≤ 1

/-- Analytic rank one (`L(f, 1) = 0` and `L'(f, 1) ≠ 0`) implies `r + c ≤ 2`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).«ker»
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ r c m : ℕ,
      ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
      deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      0 < T → D = 2 ^ r * T →
      (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) →
      r + c ≤ 2

/-- Higher analytic rank (`2 ≤ a`) implies `r + c ≤ a + 1`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).«ker»
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ a r c m : ℕ,
      2 ≤ a →
      (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      0 < T → D = 2 ^ r * T →
      (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) →
      r + c ≤ a + 1

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3.H3 := by
  intro h0 h1 h2 E _ N _ f hmatch
  dsimp only
  intro a r c m hvan hne hT hD htail
  rcases a with _ | _ | a'
  · rw [iteratedDeriv_zero] at hne
    exact h0 E N f hmatch r c m hne hT hD htail
  · have hz : ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 := by
      have h0' := hvan 0 (by omega)
      rwa [iteratedDeriv_zero] at h0'
    rw [iteratedDeriv_one] at hne
    exact h1 E N f hmatch r c m hz hne hT hD htail
  · exact h2 E N f hmatch (a' + 2) r c m (by omega) hvan hne hT hD htail

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3_H3_R1
