import OMAStatements.S_mo_513505

open Metric Set OMA.S_mo_513505

theorem OMA.solution : type_of% @OMA.S_mo_513505.main := by
  intro a b C r hr x hx y hy u v hu hv huv
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨t, ht, hyt⟩ := hy
  let z := u * s + v * t
  have hz : z ∈ Icc a b := convex_Icc a b hs ht hu hv huv
  refine ⟨z, hz, ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hxs hyt ⊢
  have he : u • x + v • y - C z =
      u • (x - C s) + v • (y - C t) + (u • C s + v • C t - C z) := by
    simp only [smul_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖u • (x - C s) + v • (y - C t)‖ + ‖u • C s + v • C t - C z‖ :=
      norm_add_le _ _
    _ ≤ (‖u • (x - C s)‖ + ‖v • (y - C t)‖) + ‖u • C s + v • C t - C z‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ r z := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
      have h1 := mul_le_mul_of_nonneg_left hxs hu
      have h2 := mul_le_mul_of_nonneg_left hyt hv
      have h3 := hr s hs t ht u v hu hv huv
      change ‖u • C s + v • C t - C z‖ ≤ r z - (u * r s + v * r t) at h3
      linarith
