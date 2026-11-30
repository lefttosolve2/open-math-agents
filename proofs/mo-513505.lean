import OMAStatements.S_mo_513505

open Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_513505.main := by
  intro a b C r h
  rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ u v hu hv huv
  refine ⟨u * s + v * t, (convex_Icc a b hs ht hu hv huv), ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hx hy ⊢
  have hsplit : u • x + v • y - C (u * s + v * t) =
      (u • (x - C s) + v • (y - C t)) +
        (u • C s + v • C t - C (u * s + v * t)) := by
    simp only [smul_sub]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖u • (x - C s) + v • (y - C t)‖ +
        ‖u • C s + v • C t - C (u * s + v * t)‖ := norm_add_le _ _
    _ ≤ _ := by
      have hchord := h s hs t ht u v hu hv huv
      have hmix := norm_add_le (u • (x - C s)) (v • (y - C t))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu,
        abs_of_nonneg hv] at hmix
      linarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv]
