import OMAStatements.S_arxiv_2502_17616
import Mathlib

-- The hypothesis IsUniformization K a f is contradictory when a lies on the arc K:
-- f maps the open unit disk onto a set containing every (z - a)⁻¹ with z outside K,
-- and that set is unbounded because K has empty interior (it is a Lipschitz image of
-- an interval, hence of Hausdorff dimension at most one), while continuity of f on the
-- closed unit disk forces the image to be bounded.
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_17616.main := by
  intro K hK a ha f hf
  exfalso
  obtain ⟨γ, α, C, hα0, hα1, hC, -, hγK, hdiff, -, hH⟩ := hK
  obtain ⟨hbij, -, hcont, -, -⟩ := hf
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖derivWithin γ (Set.Icc 0 1) t‖₊ ≤
        (‖derivWithin γ (Set.Icc 0 1) 0‖ + C).toNNReal := by
    intro t ht
    have h1 := hH t ht 0 h0
    have h2 : |t - 0| ^ α ≤ 1 := by
      apply Real.rpow_le_one (abs_nonneg _) _ hα0.le
      rw [sub_zero, abs_of_nonneg ht.1]
      exact ht.2
    have h3 : ‖derivWithin γ (Set.Icc 0 1) t‖ ≤ ‖derivWithin γ (Set.Icc 0 1) 0‖ + C := by
      have h4 := norm_le_insert' (derivWithin γ (Set.Icc 0 1) t) (derivWithin γ (Set.Icc 0 1) 0)
      have h5 : C * |t - 0| ^ α ≤ C := mul_le_of_le_one_right hC h2
      linarith
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (add_nonneg (norm_nonneg _) hC)]
    exact h3
  have hlip := (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_derivWithin_le hdiff hbound
  have hdim : dimH K ≤ 1 := by
    rw [← hγK]
    calc dimH (γ '' Set.Icc 0 1) ≤ dimH (Set.Icc (0 : ℝ) 1) := hlip.dimH_image_le
      _ ≤ dimH (Set.univ : Set ℝ) := dimH_mono (Set.subset_univ _)
      _ = 1 := Real.dimH_univ
  have hint : a ∉ interior K := by
    intro hin
    have h2 : dimH K = Module.finrank ℝ ℂ := Real.dimH_of_nonempty_interior ⟨a, hin⟩
    rw [h2, Complex.finrank_real_complex] at hdim
    norm_num at hdim
  have hcomp : IsCompact (f '' Metric.closedBall 0 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hcont
  obtain ⟨R, hR, hM⟩ := hcomp.isBounded.exists_pos_norm_le
  have hnot : ¬ Metric.ball a R⁻¹ ⊆ K := by
    intro hsub
    exact hint (mem_interior.mpr ⟨_, hsub, Metric.isOpen_ball,
      Metric.mem_ball_self (inv_pos.mpr hR)⟩)
  obtain ⟨z, hz, hzK⟩ := Set.not_subset.mp hnot
  have hza : z ≠ a := fun h => hzK (h ▸ ha)
  have hmem : (z - a)⁻¹ ∈ insert (0 : ℂ) ((fun z : ℂ => (z - a)⁻¹) '' Kᶜ) :=
    Set.mem_insert_of_mem _ ⟨z, hzK, rfl⟩
  obtain ⟨x, hx, hfx⟩ := hbij.surjOn hmem
  have hx' : x ∈ Metric.ball (0 : ℂ) 1 := hx
  have hxc : x ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hx'
  have h5 : ‖f x‖ ≤ R := hM _ ⟨x, hxc, rfl⟩
  rw [hfx, norm_inv] at h5
  have h6 : ‖z - a‖ < R⁻¹ := by
    have := Metric.mem_ball.mp hz
    rwa [dist_eq_norm] at this
  have h7 : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  have h9 : ‖z - a‖ * R < 1 := by
    calc ‖z - a‖ * R < R⁻¹ * R := mul_lt_mul_of_pos_right h6 hR
      _ = 1 := inv_mul_cancel₀ hR.ne'
  have h10 : (1 : ℝ) ≤ ‖z - a‖ * R := by
    calc (1 : ℝ) = ‖z - a‖ * ‖z - a‖⁻¹ := (mul_inv_cancel₀ h7.ne').symm
      _ ≤ ‖z - a‖ * R := mul_le_mul_of_nonneg_left h5 h7.le
  linarith
