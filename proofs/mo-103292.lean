import OMAStatements.S_mo_103292

open scoped RealInnerProductSpace
open OMA.S_mo_103292

theorem OMA.solution : type_of% @OMA.S_mo_103292.main := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  refine ⟨2, le_rfl, K, Metric.isClosed_closedBall, convex_closedBall 0 1,
    ⟨0, by rw [interior_closedBall _ one_ne_zero]; exact Metric.mem_ball_self one_pos⟩,
    fun x => (2 - ‖x‖ ^ 2) • x, ⟨1, one_pos, fun x hx y hy h => ?_⟩, fun ⟨γ, hγ, hm⟩ => ?_⟩
  · have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.1 hx, norm_nonneg x]
    have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.1 hy, norm_nonneg y]
    simp only [real_inner_smul_left] at h ⊢
    have h0 : 0 ≤ ⟪x, y - x⟫ := by nlinarith
    have hsp : ⟪y, y - x⟫ = ⟪x, y - x⟫ + ‖y - x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_left, add_sub_cancel]
    nlinarith [sq_nonneg ‖y - x‖]
  · let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    let a : EuclideanSpace ℝ (Fin 2) := (9 / 10 : ℝ) • e
    have ha : ‖a‖ = 9 / 10 := by rw [norm_smul, he]; norm_num
    have h := hm a (by simp [K, ha]; norm_num) e (by simp [K, he])
    have hd : e - a = (1 / 10 : ℝ) • e := by dsimp [a]; rw [← sub_eq_zero]; module
    have hf : (2 - ‖e‖ ^ 2) • e - (2 - ‖a‖ ^ 2) • a = (-71 / 1000 : ℝ) • e := by
      dsimp [a]; rw [ha, he, ← sub_eq_zero]; module
    rw [hf, hd, real_inner_smul_left, real_inner_smul_right, hee, norm_smul, he] at h
    norm_num at h; nlinarith
