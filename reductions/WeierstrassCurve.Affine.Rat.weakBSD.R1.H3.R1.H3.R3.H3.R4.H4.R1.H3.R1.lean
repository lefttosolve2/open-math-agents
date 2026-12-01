import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H4.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H4.R1.H3
-- Credit: @LiJiaHua1024

/-! Split the upper comparison between the central logarithmic slope of `L`
and the dyadic Selmer/Tate-Shafarevich count into three arithmetic regimes by
rational 2-torsion and integrality of the `j`-invariant (`E.«j».den = 1`):
H1: curves with a nontrivial rational 2-torsion point, where 2-isogeny descent
    governs the dyadic quotient `D * s (n + 1) / (T * s n)`;
H2: curves without nontrivial rational 2-torsion and with integral `j`-invariant
    (potentially good reduction everywhere);
H3: curves without nontrivial rational 2-torsion and with non-integral
    `j`-invariant (multiplicative reduction at some finite prime). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1_H3_R1

open Filter Set
open scoped Topology

/-- Upper logarithmic slope comparison for elliptic curves with a nontrivial
rational 2-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    2 ≤ analyticOrderAt L 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ᶠ n in atTop, ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» ≤
        (Nat.log 2 (D * s (n + 1) / (T * s n)) : ℝ) + 3 / 2

/-- Upper logarithmic slope comparison for elliptic curves without rational
2-torsion and with integral `j`-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    2 ≤ analyticOrderAt L 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ᶠ n in atTop, ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» ≤
        (Nat.log 2 (D * s (n + 1) / (T * s n)) : ℝ) + 3 / 2

/-- Upper logarithmic slope comparison for elliptic curves without rational
2-torsion and with non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    2 ≤ analyticOrderAt L 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ᶠ n in atTop, ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» ≤
        (Nat.log 2 (D * s (n + 1) / (T * s n)) : ℝ) + 3 / 2

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1.H3 := by
  intro h1 h2 h3 E _ N _ f hf
  dsimp only
  intro hord
  classical
  by_cases htor : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h1 E N f hf hord htor
  · by_cases hj : E.«j».den = 1
    · exact h2 E N f hf hord htor hj
    · exact h3 E N f hf hord htor hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1_H3_R1
