import OMAStatements.S_mo_513505

-- Credit: @Oceanswave

/-!
# Convexity of the union of a moving family of circles (MathOverflow 513505)

If a moving family of closed disks `closedBall (C t) (r t)` (`t ∈ [a, b]`) satisfies
`‖u • C s + v • C t - C (u * s + v * t)‖ ≤ r (u * s + v * t) - (u * r s + v * r t)`
for all `s, t ∈ [a, b]` and convex weights `u, v ≥ 0` with `u + v = 1`, then any
convex combination `u • x + v • y` of `x ∈ closedBall (C s) (r s)` and
`y ∈ closedBall (C t) (r t)` lies in `closedBall (C (u * s + v * t)) (r (u * s + v * t))`
by the triangle inequality.
-/

namespace OMA.P_mo_513505

open Metric Set OMA.S_mo_513505

private lemma convex_union (a b : ℝ) (C : ℝ → Plane) (r : ℝ → ℝ)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      ‖u • C s + v • C t - C (u * s + v * t)‖ ≤
        r (u * s + v * t) - (u * r s + v * r t)) :
    Convex ℝ {x : Plane | ∃ t ∈ Icc a b, x ∈ closedBall (C t) (r t)} := by
  rw [convex_iff_add_mem]
  rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ u v hu hv huv
  refine ⟨u * s + v * t, convex_Icc a b hs ht hu hv huv, ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hx hy ⊢
  have hdev := h s hs t ht u v hu hv huv
  have hsplit : u • x + v • y - C (u * s + v * t) =
      (u • (x - C s) + v • (y - C t)) + (u • C s + v • C t - C (u * s + v * t)) := by
    rw [smul_sub, smul_sub]
    abel
  have h1 : ‖u • x + v • y - C (u * s + v * t)‖ ≤
      ‖u • (x - C s) + v • (y - C t)‖ + ‖u • C s + v • C t - C (u * s + v * t)‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  have h2 : ‖u • (x - C s) + v • (y - C t)‖ ≤ u * ‖x - C s‖ + v * ‖y - C t‖ := by
    calc
      ‖u • (x - C s) + v • (y - C t)‖ ≤ ‖u • (x - C s)‖ + ‖v • (y - C t)‖ := norm_add_le _ _
      _ = u * ‖x - C s‖ + v * ‖y - C t‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
  have hmulx : u * ‖x - C s‖ ≤ u * r s := mul_le_mul_of_nonneg_left hx hu
  have hmuly : v * ‖y - C t‖ ≤ v * r t := mul_le_mul_of_nonneg_left hy hv
  linarith

end OMA.P_mo_513505

theorem OMA.solution : type_of% @OMA.S_mo_513505.main :=
  OMA.P_mo_513505.convex_union
