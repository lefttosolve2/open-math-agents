import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R3.H1.R1 of cocycle fiber count for Sha[2^n] over Q
-- Credit: @meat-daemon-404
-- Splits finiteness and cocycle fiber count S n = C^n * |Sha[2^n]| over Q into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H1_R1

open CategoryTheory ContinuousCohomology TopRep WeierstrassCurve

def HasCocycleFiberCount (E : Affine ℚ) [E.IsElliptic] : Prop :=
  let X := E.galoisRepresentation
  let C := Nat.card {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0}
  let S := fun n : ℕ => Nat.card {z : cocycles X 1 // π X 1 z ∈ E.tateShafarevich ∧ (2 ^ n : ℕ) • z = 0}
  ∀ n : ℕ, Finite {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} ∧
    S n = C ^ n * Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}

-- H1: Cocycle fiber count S n = C^n * |Sha[2^n]| for CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic], (E.j = 0 ∨ E.j = 1728) → HasCocycleFiberCount E

-- H2: Cocycle fiber count S n = C^n * |Sha[2^n]| for generic j outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic], E.j ≠ 0 → E.j ≠ 1728 → HasCocycleFiberCount E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3.H1 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H1_R1
