import OMAStatements.S_mo_203788

-- Problem: mo-203788 (statement written in this run, statements/mo-203788.lean)
-- Credit: @julianibarz

open Set Metric OMA.S_mo_203788
open scoped Gradient

private theorem mo203788_frontier_nonempty {n : ℕ} (hn : 0 < n)
    {Ω : Set (Space n)} (hopen : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) : (frontier Ω).Nonempty := by
  by_contra hempty
  have hfrontier : frontier Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
  have hclosure : closure Ω = Ω := by
    rw [frontier, hopen.interior_eq, Set.sdiff_eq_empty] at hfrontier
    exact subset_antisymm hfrontier subset_closure
  have hclosed : IsClosed Ω := by
    rw [← hclosure]
    exact isClosed_closure
  have hclopen : IsClopen Ω := ⟨hclosed, hopen⟩
  have hall : Ω = univ := (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbounded
  let i : Fin n := ⟨0, hn⟩
  have hv : EuclideanSpace.single i (|R| + 1) ∈ Ω := by simp [hall]
  have hnorm : |(|R| + 1)| ≤ R := by
    simpa only [EuclideanSpace.norm_single, Real.norm_eq_abs] using hR _ hv
  rw [abs_of_nonneg (show 0 ≤ |R| + 1 by positivity)] at hnorm
  linarith [le_abs_self R]

theorem OMA.solution : type_of% @OMA.S_mo_203788.main := by
  intro n hn Ω U φ d h
  refine ⟨1, Nat.one_pos, ?_⟩
  change ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x ∈ Ω,
    infDist x (frontier Ω) < r →
    |inner ℝ (residual φ d x) (gradient d x)| ≤ C * infDist x (frontier Ω) ^ 1
  by_cases hΩ : Ω.Nonempty
  · have hne := mo203788_frontier_nonempty hn h.domain_open h.domain_bounded hΩ
    have hK : IsCompact (frontier Ω) :=
      h.domain_bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    obtain ⟨r, hr, hU⟩ := hK.exists_cthickening_subset_open h.collar_open h.collar_contains
    have hderiv : ContinuousOn (fderiv ℝ (residual φ d)) U :=
      h.smooth_residual.continuousOn_fderiv_of_isOpen h.collar_open (by norm_num)
    have hcompact : IsCompact (cthickening r (frontier Ω)) := hK.cthickening
    obtain ⟨M, hM⟩ := hcompact.bddAbove_image (hderiv.norm.mono hU)
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), r, hr, ?_⟩
    intro x _ hxr
    obtain ⟨y, hy, hdist⟩ := hK.exists_infDist_eq_dist hne x
    have hxball : x ∈ ball y r := by rwa [mem_ball, ← hdist]
    have hyball : y ∈ ball y r := mem_ball_self hr
    have hball : ball y r ⊆ cthickening r (frontier Ω) :=
      ball_subset_closedBall.trans (closedBall_subset_cthickening hy r)
    have hdiff : ∀ z ∈ ball y r, DifferentiableAt ℝ (residual φ d) z := by
      intro z hz
      have hzU := hU (hball hz)
      exact (h.smooth_residual.differentiableOn (by norm_num)).differentiableAt
        (h.collar_open.mem_nhds hzU)
    have hbound : ∀ z ∈ ball y r, ‖fderiv ℝ (residual φ d) z‖ ≤ max M 1 := by
      intro z hz
      exact (hM ⟨z, hball hz, rfl⟩).trans (le_max_left _ _)
    have hmean := Convex.norm_image_sub_le_of_norm_fderiv_le
      hdiff hbound (convex_ball y r) hyball hxball
    rw [(h.boundary_values y hy).2, sub_zero, ← dist_eq_norm, ← hdist] at hmean
    have hnormal := abs_real_inner_le_norm (residual φ d x) (gradient d x)
    rw [h.unit_normal x (hU (hball hxball)), mul_one] at hnormal
    simpa only [pow_one] using hnormal.trans hmean
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun x hx _ => (hΩ ⟨x, hx⟩).elim⟩
