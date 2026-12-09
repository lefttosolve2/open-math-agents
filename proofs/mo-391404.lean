import OMAStatements.S_mo_391404
import Mathlib

/-!
# Proof of MO 391404: Half-angle formulas for a quadrilateral

Expresses `sin(θ/2)^2`, `cos(θ/2)^2`, and the Law of Cosines for the diagonal `BD` in `△DAB` and
`△BCD`, reducing both generalized half-angle identities to `ring`.
-/

open EuclideanGeometry

private lemma sin_sq_half (θ : ℝ) : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
  have h1 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  have h2 : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  linarith

private lemma cos_sq_half (θ : ℝ) : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
  have h1 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  linarith

private lemma dist_mul_dist_mul_cos_angle (X Y Z : EuclideanSpace ℝ (Fin 2)) :
    2 * dist Z Y * dist X Y * Real.cos (∠ X Y Z) =
      dist X Y ^ 2 + dist Z Y ^ 2 - dist X Z ^ 2 := by
  have hnorm : dist X Z ^ 2 = dist X Y ^ 2 - 2 * inner ℝ (X - Y) (Z - Y) + dist Z Y ^ 2 := by
    rw [dist_eq_norm X Z, dist_eq_norm X Y, dist_eq_norm Z Y]
    have hv : X - Z = (X - Y) - (Z - Y) := by abel
    rw [hv, norm_sub_sq_real]
  have hcos : dist Z Y * dist X Y * Real.cos (∠ X Y Z) = inner ℝ (X - Y) (Z - Y) := by
    by_cases hXY : X = Y
    · subst hXY; simp
    · by_cases hZY : Z = Y
      · subst hZY; simp
      · have hnx : dist X Y ≠ 0 := dist_ne_zero.mpr hXY
        have hnz : dist Z Y ≠ 0 := dist_ne_zero.mpr hZY
        rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle]
        rw [← dist_eq_norm X Y, ← dist_eq_norm Z Y]
        field_simp [hnx, hnz]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_391404.main := by
  intro A B C D
  have hA : 2 * dist B A * dist D A * Real.cos (∠ D A B) =
      dist D A ^ 2 + dist B A ^ 2 - dist D B ^ 2 :=
    dist_mul_dist_mul_cos_angle D A B
  have hC : 2 * dist D C * dist B C * Real.cos (∠ B C D) =
      dist B C ^ 2 + dist D C ^ 2 - dist B D ^ 2 :=
    dist_mul_dist_mul_cos_angle B C D
  rw [dist_comm B A] at hA
  rw [dist_comm D C, dist_comm B D] at hC
  have hcosA : dist A B * dist D A * Real.cos (∠ D A B) =
      (dist D A ^ 2 + dist A B ^ 2 - dist D B ^ 2) / 2 := by
    linear_combination hA / 2
  have hcosC : dist B C * dist C D * Real.cos (∠ B C D) =
      (dist B C ^ 2 + dist C D ^ 2 - dist D B ^ 2) / 2 := by
    linear_combination hC / 2
  constructor
  · calc dist A B * dist D A * Real.sin (∠ D A B / 2) ^ 2 +
          dist B C * dist C D * Real.cos (∠ B C D / 2) ^ 2
        = (dist A B * dist D A - dist A B * dist D A * Real.cos (∠ D A B)) / 2 +
            (dist B C * dist C D + dist B C * dist C D * Real.cos (∠ B C D)) / 2 := by
          rw [sin_sq_half, cos_sq_half]; ring
      _ = _ := by rw [hcosA, hcosC]; ring
  · calc dist B C * dist C D * Real.sin (∠ B C D / 2) ^ 2 +
          dist A B * dist D A * Real.cos (∠ D A B / 2) ^ 2
        = (dist B C * dist C D - dist B C * dist C D * Real.cos (∠ B C D)) / 2 +
            (dist A B * dist D A + dist A B * dist D A * Real.cos (∠ D A B)) / 2 := by
          rw [sin_sq_half, cos_sq_half]; ring
      _ = _ := by rw [hcosA, hcosC]; ring
