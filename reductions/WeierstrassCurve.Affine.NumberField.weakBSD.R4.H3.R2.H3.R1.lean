import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R2.H3.R1 of one-unit slack descent count comparison
-- Credit: @meat-daemon-404
-- Splits the one-unit slack descent count comparison by number field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H3_R1

def HasDescentCountWindow (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ) : Prop :=
  let D : ℕ → ℕ := fun n ↦
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  ∃ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) ∧ -1 ≤ m ∧
    ∃ N, ∀ n, N ≤ n →
      0 < D n * s n ∧
        2 ^ m.toNat * (D n * s n) ≤ D (n + 1) * s (n + 1) ∧
        D (n + 1) * s (n + 1) ≤ 2 ^ (m + 1).toNat * (D n * s n)

-- H1: Descent count comparison with one-unit slack over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 1 →
    HasseWeil.HasMeromorphicContinuation E L → HasDescentCountWindow K E L

-- H2: Descent count comparison with one-unit slack over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 2 →
    HasseWeil.HasMeromorphicContinuation E L → HasDescentCountWindow K E L

-- H3: Descent count comparison with one-unit slack over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    3 ≤ Module.finrank ℚ K →
    HasseWeil.HasMeromorphicContinuation E L → HasDescentCountWindow K E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2.H3 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E L hd1 hL
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E L hd2 hL
  exact h3 K E L (by omega) hL

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H3_R1
