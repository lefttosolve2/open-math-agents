import OMAStatements.S_mo_150684

open MeasureTheory
open scoped ContDiff

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def coords : Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)

/-- Squaring the first coordinate folds the plane onto a closed half-plane. -/
private noncomputable def fold (x : Plane) : Plane :=
  coords.symm ![(x 0) ^ 2, x 1]

/-- The first coordinate axis crosses the boundary of the image at zero. -/
private noncomputable def axis (t : ℝ) : Plane :=
  coords.symm ![t, 0]

private theorem fold_smooth : ContDiff ℝ ∞ fold := by
  apply contDiff_piLp'
  intro i
  fin_cases i
  · have h0 : ContDiff ℝ ∞ (fun x : Plane => x 0) := contDiff_piLp_apply 2
    exact h0.pow 2
  · exact contDiff_piLp_apply 2

private theorem fold_null_fiber (y : Plane) : μH[1] (fold ⁻¹' {y}) = 0 := by
  classical
  have := Measure.nullSingletonClass_hausdorff Plane (d := 1) zero_lt_one
  by_cases h : (fold ⁻¹' {y}).Nonempty
  · obtain ⟨p, hp⟩ := h
    have hsub : fold ⁻¹' {y} ⊆ {p, coords.symm ![-p 0, p 1]} := by
      intro x hx
      have heq : fold x = fold p :=
        (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hp).symm
      have h0 : (x 0) ^ 2 = (p 0) ^ 2 := congrArg (fun v : Plane => v 0) heq
      have h1 := congrArg (fun v : Plane => v 1) heq
      change x 1 = p 1 at h1
      have hz : (x 0 - p 0) * (x 0 + p 0) = 0 := by
        linear_combination h0
      apply Set.mem_insert_iff.mpr
      rcases mul_eq_zero.mp hz with hn | hn
      · left
        apply coords.injective
        funext i
        fin_cases i
        · exact sub_eq_zero.mp hn
        · exact h1
      · right
        apply Set.mem_singleton_iff.mpr
        apply coords.injective
        funext i
        fin_cases i
        · exact eq_neg_of_add_eq_zero_left hn
        · exact h1
    exact ((Set.finite_singleton _).insert _).subset hsub |>.measure_zero _
  · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]

private theorem fold_not_open : ¬ IsOpenMap fold := by
  intro hopen
  have hline : Continuous (fun t : ℝ => ![t, (0 : ℝ)]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have haxis : Continuous axis := coords.symm.continuous.comp hline
  have hOpen : IsOpen (axis ⁻¹' (fold '' Set.univ)) :=
    (hopen Set.univ isOpen_univ).preimage haxis
  have hzero : (0 : ℝ) ∈ axis ⁻¹' (fold '' Set.univ) := by
    refine ⟨0, Set.mem_univ _, ?_⟩
    apply coords.injective
    simp [fold, axis]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOpen 0 hzero
  have hneg : -ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
    linarith
  obtain ⟨x, _, hx⟩ := hball hneg
  have heq : (x 0) ^ 2 = -ε / 2 := congrArg (fun v : Plane => v 0) hx
  linarith [sq_nonneg (x 0)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150684.main) := by
  intro h
  exact fold_not_open (h fold fold_smooth fold_null_fiber)
