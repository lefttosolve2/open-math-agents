import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R1.H3.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R1.H3.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the absence of nonzero infinitely 2-divisible elements in the 2-torsion Tate-Shafarevich
subgroup of 2-torsion-free primitive short integral Weierstrass curves `y² = x³ + Ax + B` by the
sign of the discriminant `Δ = -16 (4 A³ + 27 B²)`:

- `H1`: `4 A³ + 27 B² < 0` (`Δ > 0`), where the cubic `x³ + Ax + B` has three real roots and the
  real locus has two connected components.
- `H2`: `0 < 4 A³ + 27 B²` (`Δ < 0`), where the cubic `x³ + Ax + B` has one real root and the real
  locus is connected.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1_H3_R1

/-- Triviality of the infinitely 2-divisible subgroup inside the 2-torsion Tate-Shafarevich group
on the positive-discriminant family (`4 A³ + 27 B² < 0`, disconnected real locus). -/
def H1 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 < 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    let S := W.tateShafarevich
    ∀ x : S, x ∈ (nsmulAddMonoidHom (α := S) 2).ker →
      (∀ n : ℕ, x ∈ (nsmulAddMonoidHom (α := S) (2 ^ n)).range) → x = 0

/-- Triviality of the infinitely 2-divisible subgroup inside the 2-torsion Tate-Shafarevich group
on the negative-discriminant family (`0 < 4 A³ + 27 B²`, connected real locus). -/
def H2 : Prop :=
  ∀ A B : ℤ, 0 < 4 * A ^ 3 + 27 * B ^ 2 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    let S := W.tateShafarevich
    ∀ x : S, x ∈ (nsmulAddMonoidHom (α := S) 2).ker →
      (∀ n : ℕ, x ∈ (nsmulAddMonoidHom (α := S) (2 ^ n)).range) → x = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1.H3 := by
  intro h1 h2 A B hdisc hprim hroot
  by_cases hlt : 4 * A ^ 3 + 27 * B ^ 2 < 0
  · exact h1 A B hlt hprim hroot
  · exact h2 A B (by omega) hprim hroot

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1_H3_R1
