import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H4.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H4
-- Credit: @LiJiaHua1024

/-!
Discharges the analytic rank 0 and analytic rank 1 cases directly (`j = 0 ≤ r + 1` and
`j = 1 ≤ r + 1`), and splits the remaining higher-order vanishing regime
(`iteratedDeriv 0 = 0` and `iteratedDeriv 1 = 0`) into three disjoint arithmetic regimes
by integrality of `E.«j»` and existence of a nontrivial rational 2-torsion point:
- `H1`: integral `j`-invariant (`E.«j».den = 1`) with a nontrivial rational 2-torsion point.
- `H2`: integral `j`-invariant (`E.«j».den = 1`) without a nontrivial rational 2-torsion point.
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H4_R1

/-- Upper bound `j ≤ r + 1` in the higher-order regime for curves with integral `j`-invariant and rational 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∃ k : ℕ, iteratedDeriv k (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) →
    iteratedDeriv 0 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    iteratedDeriv 1 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    E.«j».den = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).«ker»
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let r := Nat.log 2 (Nat.card (E.Point ⧸ U) * Nat.card V)
    ∃ j ≤ r + 1, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

/-- Upper bound `j ≤ r + 1` in the higher-order regime for curves with integral `j`-invariant and no rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∃ k : ℕ, iteratedDeriv k (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) →
    iteratedDeriv 0 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    iteratedDeriv 1 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    E.«j».den = 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).«ker»
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let r := Nat.log 2 (Nat.card (E.Point ⧸ U) * Nat.card V)
    ∃ j ≤ r + 1, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

/-- Upper bound `j ≤ r + 1` in the higher-order regime for curves with non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∃ k : ℕ, iteratedDeriv k (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) →
    iteratedDeriv 0 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    iteratedDeriv 1 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    E.«j».den ≠ 1 →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).«ker»
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let r := Nat.log 2 (Nat.card (E.Point ⧸ U) * Nat.card V)
    ∃ j ≤ r + 1, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1.H4 := by
  intro h1 h2 h3 E _ N _ f hf hne
  classical
  by_cases h0 : iteratedDeriv 0 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0
  · by_cases h1d : iteratedDeriv 1 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0
    · by_cases hj : E.«j».den = 1
      · by_cases h2t : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
        · exact h1 E N f hf hne h0 h1d hj h2t
        · exact h2 E N f hf hne h0 h1d hj h2t
      · exact h3 E N f hf hne h0 h1d hj
    · intro U V r
      exact ⟨1, Nat.succ_le_succ (Nat.«zero_le» r), h1d⟩
  · intro U V r
    exact ⟨0, Nat.«zero_le» (r + 1), h0⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H4_R1
