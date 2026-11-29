import OMAStatements.S_mo_391404

open EuclideanGeometry

theorem OMA.solution : type_of% @OMA.S_mo_391404.main := by
  intro A B C D
  have hA := law_cos D A B; rw [dist_comm D B, dist_comm B A] at hA
  have hC := law_cos B C D; rw [dist_comm D C] at hC
  have hcos : ∀ θ : ℝ, 2 * Real.cos (θ / 2) ^ 2 = 1 + Real.cos θ := fun θ => by
    have h := Real.cos_two_mul (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith
  have hsin : ∀ θ : ℝ, 2 * Real.sin (θ / 2) ^ 2 = 1 - Real.cos θ := fun θ => by linarith [hcos θ, Real.sin_sq_add_cos_sq (θ / 2)]
  exact ⟨by linear_combination (dist A B * dist D A / 2) * hsin (∠ D A B) + (dist B C * dist C D / 2) * hcos (∠ B C D) - (1 / 4 : ℝ) * hA + (1 / 4 : ℝ) * hC,
    by linear_combination (dist B C * dist C D / 2) * hsin (∠ B C D) + (dist A B * dist D A / 2) * hcos (∠ D A B) + (1 / 4 : ℝ) * hA - (1 / 4 : ℝ) * hC⟩
