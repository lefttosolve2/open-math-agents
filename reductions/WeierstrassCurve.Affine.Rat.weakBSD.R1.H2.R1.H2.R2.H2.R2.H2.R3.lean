import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R2.H2.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits the dyadic Tate-Shafarevich layer non-divisibility over the 2-division
splitting field `K` of a rational elliptic curve `E` by the field degree `[K : ℚ]`:
- `H1`: full rational 2-torsion (`[K : ℚ] = 1`, so `K ≃ ℚ` and no proper base change is needed);
- `H2`: non-trivial 2-division Galois extension (`2 ≤ [K : ℚ]`, covering quadratic,
  cyclic cubic, and `S_3`-sextic 2-division fields).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R3

/-- Dyadic layer non-divisibility when the 2-division splitting field has degree 1
(full rational 2-torsion). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let K := E.twoTorsionPolynomial.«toPoly».SplittingField
    letI : NumberField K := NumberField.«of_module_finite» ℚ _
    Module.finrank ℚ K = 1 →
    ∃ n : ℕ, ¬ 2 ^ n ∣ Nat.card {y : (E.«baseChange» K).toAffine.tateShafarevich // 2 ^ n • y = 0}

/-- Dyadic layer non-divisibility when the 2-division splitting field is a proper
Galois extension of `ℚ` (degree at least 2). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let K := E.twoTorsionPolynomial.«toPoly».SplittingField
    letI : NumberField K := NumberField.«of_module_finite» ℚ _
    2 ≤ Module.finrank ℚ K →
    ∃ n : ℕ, ¬ 2 ^ n ∣ Nat.card {y : (E.«baseChange» K).toAffine.tateShafarevich // 2 ^ n • y = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro h1 h2 E _
  let K := E.twoTorsionPolynomial.«toPoly».SplittingField
  letI : NumberField K := NumberField.«of_module_finite» ℚ _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd : Module.finrank ℚ K = 1
  · exact h1 E hd
  · exact h2 E (by omega)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R3
