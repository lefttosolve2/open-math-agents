import OMAStatements.S_mo_391404

open EuclideanGeometry

theorem OMA.solution : type_of% @OMA.S_mo_391404.main := by
  intro A B C D
  have hsin : ∀ θ : ℝ, Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
    intro θ
    have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
    rw [h1, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hcos : ∀ θ : ℝ, Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
    intro θ
    have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
    rw [h1, Real.cos_two_mul]
    linarith
  have hDAB : dist D B * dist D B =
      dist D A * dist D A + dist B A * dist B A -
        2 * dist D A * dist B A * Real.cos (∠ D A B) :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle D A B
  have hBCD : dist B D * dist B D =
      dist B C * dist B C + dist D C * dist D C -
        2 * dist B C * dist D C * Real.cos (∠ B C D) :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle B C D
  rw [dist_comm B A] at hDAB
  rw [dist_comm B D, dist_comm D C] at hBCD
  constructor
  · rw [hsin, hcos]
    linear_combination (hBCD - hDAB) / 4
  · rw [hsin, hcos]
    linear_combination (hDAB - hBCD) / 4
