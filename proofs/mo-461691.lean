import OMAStatements.S_mo_461691

open UniformSpace Set

theorem OMA.solution : type_of% @OMA.S_mo_461691.main := by
  classical
  intro V _ _ hMin
  by_contra hIncomplete
  let e := Completion.toComplₗᵢ (𝕜 := ℝ) (E := V)
  obtain ⟨y, hy⟩ : ∃ y : Completion V, y ∉ range e := by
    by_contra h
    push Not at h
    have hs : Function.Surjective e := h
    exact hIncomplete (((Completion.isUniformInducing_coe V).completeSpace_congr hs).mpr
      inferInstance)
  have hY : 0 < ‖y‖ := norm_pos_iff.mpr (by
    intro hy0
    apply hy
    exact ⟨0, by simp [hy0]⟩)
  obtain ⟨f, hf, hfy⟩ := exists_dual_vector ℝ y hY.ne'
  let K : Set V := {x | ‖e x - y‖ ≤ 2 * (f (e x) - ‖y‖)}
  have hClosed : IsClosed K := by
    apply isClosed_le
    · exact (e.continuous.sub continuous_const).norm
    · exact continuous_const.mul ((f.continuous.comp e.continuous).sub continuous_const)
  have hConvex : Convex ℝ K := by
    intro x hx z hz a b ha hb hab
    change ‖e x - y‖ ≤ 2 * (f (e x) - ‖y‖) at hx
    change ‖e z - y‖ ≤ 2 * (f (e z) - ‖y‖) at hz
    change ‖e (a • x + b • z) - y‖ ≤ 2 * (f (e (a • x + b • z)) - ‖y‖)
    have hDiff : e (a • x + b • z) - y = a • (e x - y) + b • (e z - y) := by
      rw [map_add, map_smul, map_smul]
      calc
        _ = a • e x + b • e z - (a + b) • y := by rw [hab, one_smul]
        _ = _ := by
          rw [add_smul, smul_sub, smul_sub]
          abel
    calc
      _ ≤ a * ‖e x - y‖ + b * ‖e z - y‖ := by
        rw [hDiff]
        simpa [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
          norm_add_le (a • (e x - y)) (b • (e z - y))
      _ ≤ a * (2 * (f (e x) - ‖y‖)) + b * (2 * (f (e z) - ‖y‖)) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hz hb)
      _ = _ := by
        simp only [map_add, map_smul, smul_eq_mul]
        linear_combination -2 * ‖y‖ * hab
  have hAbove (x : V) (hx : x ∈ K) : ‖y‖ < ‖x‖ := by
    have hDiff : 0 < ‖e x - y‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun he ↦ hy ⟨x, he⟩)
    have hVal : f (e x) ≤ ‖x‖ := by
      have hNorm := f.le_opNorm (e x)
      rw [hf, one_mul, e.norm_map, Real.norm_eq_abs] at hNorm
      exact (le_abs_self _).trans hNorm
    change ‖e x - y‖ ≤ 2 * (f (e x) - ‖y‖) at hx
    linarith
  have hApproach (B : ℝ) (hB : ‖y‖ < B) : ∃ x ∈ K, ‖x‖ < B := by
    let t := (B - ‖y‖) / (2 * ‖y‖)
    have hT : 0 < t := div_pos (sub_pos.mpr hB) (by positivity)
    have hScale : t * ‖y‖ = (B - ‖y‖) / 2 := by
      dsimp [t]
      field_simp [hY.ne']
    let z := (1 + t) • y
    let U : Set (Completion V) :=
      {w | ‖w - y‖ < 2 * (f w - ‖y‖) ∧ ‖w‖ < B}
    have hU : IsOpen U := by
      apply IsOpen.inter
      · exact isOpen_lt (continuous_id.sub continuous_const).norm
          (continuous_const.mul (f.continuous.sub continuous_const))
      · exact isOpen_lt continuous_norm continuous_const
    have hz : z ∈ U := by
      change ‖z - y‖ < 2 * (f z - ‖y‖) ∧ ‖z‖ < B
      have hzNorm : ‖z‖ = (1 + t) * ‖y‖ := by
        rw [show z = (1 + t) • y by rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hzDiff : z - y = t • y := by
        dsimp [z]
        rw [add_smul, one_smul, add_sub_cancel_left]
      have hzEval : f z = (1 + t) * ‖y‖ := by
        simp [z, hfy]
      rw [hzDiff, norm_smul, Real.norm_of_nonneg hT.le, hzEval, hzNorm]
      exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨x, hx⟩ := Completion.denseRange_coe.exists_mem_open hU ⟨z, hz⟩
    exact ⟨x, hx.1.le, by simpa [Completion.norm_coe] using hx.2⟩
  obtain ⟨w, hw, _⟩ := hApproach (‖y‖ + 1) (by linarith)
  obtain ⟨x, ⟨hx, hLeast⟩, _⟩ := hMin K ⟨w, hw⟩ hClosed hConvex
  obtain ⟨v, hv, hLess⟩ := hApproach ‖x‖ (hAbove x hx)
  exact hLess.not_ge (hLeast v hv)
