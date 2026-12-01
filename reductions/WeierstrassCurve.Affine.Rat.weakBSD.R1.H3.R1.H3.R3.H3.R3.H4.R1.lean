import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R3.H4.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R3.H4
-- Credit: @LiJiaHua1024

/-!
Splits the analytic-order upper bound `a ≤ r + c + 1` by the 2-primary Selmer
corank `r + c`:
- `H1`: Selmer corank zero (`r = 0` and `c = 0`), giving `a ≤ 1`.
- `H2`: Selmer corank one (`r + c = 1`), giving `a ≤ 2`.
- `H3`: higher Selmer corank (`2 ≤ r + c`), giving `a ≤ r + c + 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3_H4_R1

/-- Selmer corank zero (`D = T` and eventually constant `Sha[2^n]`) implies `a ≤ 1`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).«ker»
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ a m : ℕ,
      (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      0 < T → D = T →
      (∀ n ≥ m, 0 < s n ∧ s (n + 1) = s n) →
      a ≤ 1

/-- Selmer corank one (`r + c = 1`) implies `a ≤ 2`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).«ker»
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ a r c m : ℕ,
      r + c = 1 →
      (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      0 < T → D = 2 ^ r * T →
      (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) →
      a ≤ 2

/-- Higher Selmer corank (`2 ≤ r + c`) implies `a ≤ r + c + 1`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).«ker»
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ a r c m : ℕ,
      2 ≤ r + c →
      (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      0 < T → D = 2 ^ r * T →
      (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) →
      a ≤ r + c + 1

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3.H4 := by
  intro h0 h1 h2 E _ N _ f hmatch
  dsimp only
  intro a r c m hvan hne hT hD htail
  by_cases hrc2 : 2 ≤ r + c
  · exact h2 E N f hmatch a r c m hrc2 hvan hne hT hD htail
  · by_cases hrc0 : r + c = 0
    · have hr0 : r = 0 := by omega
      have hc0 : c = 0 := by omega
      subst hr0
      subst hc0
      exact h0 E N f hmatch a m hvan hne hT (by simpa using hD)
        (fun n hn => ⟨(htail n hn).1, by simpa using (htail n hn).2⟩)
    · have hrc1 : r + c = 1 := by omega
      have ha2 := h1 E N f hmatch a r c m hrc1 hvan hne hT hD htail
      omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3_H4_R1
