import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-! Split square 3-torsion cardinality of the maximal divisible subgroup of the
Tate-Shafarevich group by number field degree: over degree-1 fields strengthen to
vanishing of 3-torsion in the divisible subgroup (yielding cardinality 1 = 1 * 1),
and separate number fields of degree at least 2. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R2

/-- Over degree-1 number fields, the maximal divisible subgroup of the
Tate-Shafarevich group has trivial 3-torsion. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∀ (D : AddSubgroup E.tateShafarevich),
      (∀ n : ℕ, 0 < n → Function.Surjective (fun x : D => n • x)) →
      (∀ B : AddSubgroup E.tateShafarevich,
        (∀ n : ℕ, 0 < n → Function.Surjective (fun x : B => n • x)) → B ≤ D) →
      ∀ x : D, (3 : ℕ) • x = 0 → x = 0

/-- Over number fields of degree at least 2, the 3-torsion of the maximal
divisible subgroup of the Tate-Shafarevich group has square cardinality. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    ∀ (D : AddSubgroup E.tateShafarevich),
      (∀ n : ℕ, 0 < n → Function.Surjective (fun x : D => n • x)) →
      (∀ B : AddSubgroup E.tateShafarevich,
        (∀ n : ℕ, 0 < n → Function.Surjective (fun x : B => n • x)) → B ≤ D) →
      IsSquare (Nat.card {x : D // (3 : ℕ) • x = 0})

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ D hdiv hmax
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd : Module.finrank ℚ K = 1
  · have htriv : ∀ x : D, (3 : ℕ) • x = 0 → x = 0 := h1 K E hd D hdiv hmax
    haveI : Unique {x : D // (3 : ℕ) • x = 0} :=
      { default := ⟨0, nsmul_zero 3⟩
        uniq := fun ⟨x, hx⟩ => Subtype.ext (htriv x hx) }
    rw [Nat.card_unique]
    exact ⟨1, rfl⟩
  · have hd2 : 2 ≤ Module.finrank ℚ K := by omega
    exact h2 K E hd2 D hdiv hmax

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R2
