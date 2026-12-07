import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R2.H2.R1 of dyadic Sha growth bound over number fields
-- Credit: @meat-daemon-404
-- Splits the eventual dyadic Sha growth bound s(n+1) <= 2 * s(n) by field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1

def HasDyadicShaGrowthBound (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] : Prop :=
  let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  ∃ N, ∀ n, N ≤ n → s (n + 1) ≤ 2 * s n

-- H1: Dyadic Sha growth bound over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → HasDyadicShaGrowthBound K E

-- H2: Dyadic Sha growth bound over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → HasDyadicShaGrowthBound K E

-- H3: Dyadic Sha growth bound over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K → HasDyadicShaGrowthBound K E

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1
