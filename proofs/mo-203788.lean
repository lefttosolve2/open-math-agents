import OMAStatements.S_mo_203788

open Set Metric OMA.S_mo_203788
open scoped ContDiff RealInnerProductSpace Gradient

lemma collar_lipschitz_mo203788 {n : ℕ} {s U : Set (Space n)}
    {f : Space n → Space n} (hs : IsCompact s) (hU : IsOpen U) (hsub : s ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) :
    ∃ r > (0 : ℝ), cthickening r s ⊆ U ∧ ∃ K : NNReal, LipschitzOnWith K f (cthickening r s) := by
  obtain ⟨r, hr, hru⟩ := hs.exists_cthickening_subset_open hU hsub
  refine ⟨r, hr, hru, LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs.cthickening ?_⟩
  intro x hx
  have hd : ContDiffAt ℝ 1 f x := (hf.of_le (by norm_num)).contDiffAt (hU.mem_nhds (hru hx))
  obtain ⟨K, t, ht, hl⟩ := hd.exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hl⟩

theorem OMA.solution : type_of% @OMA.S_mo_203788.main := by
  intro n hn Ω U φ d h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hproper : Ω ≠ univ := fun heq =>
    NormedSpace.unbounded_univ ℝ (Space n) (heq ▸ h.domain_bounded)
  have hc : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (h.domain_bounded.closure.subset frontier_subset_closure)
  obtain ⟨r, hr, hru, K, hK⟩ :=
    collar_lipschitz_mo203788 hc h.collar_open h.collar_contains h.smooth_residual
  refine ⟨1, by norm_num, (K : ℝ) + 1, by positivity, r, hr, ?_⟩
  intro x hx hxr
  have hne : (frontier Ω).Nonempty := nonempty_frontier_iff.mpr ⟨⟨x, hx⟩, hproper⟩
  obtain ⟨y, hy, heq⟩ := hc.exists_infDist_eq_dist hne x
  have hxc : x ∈ cthickening r (frontier Ω) :=
    thickening_subset_cthickening r (frontier Ω) ((mem_thickening_iff_infDist_lt hne).mpr hxr)
  have hyc : y ∈ cthickening r (frontier Ω) := self_subset_cthickening (frontier Ω) hy
  have hdist := hK.dist_le_mul x hxc y hyc
  rw [(h.boundary_values y hy).2, dist_zero_right, ← heq] at hdist
  calc
    _ ≤ ‖residual φ d x‖ * ‖gradient d x‖ := abs_real_inner_le_norm _ _
    _ = ‖residual φ d x‖ := by rw [h.unit_normal x (hru hxc), mul_one]
    _ ≤ (K : ℝ) * infDist x (frontier Ω) := hdist
    _ ≤ _ := by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (by linarith) infDist_nonneg
