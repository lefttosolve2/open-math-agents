import OMAStatements.S_mo_118879

-- Problem: Viscosity solution of the PDE
-- Upstream: statements/mo-118879.lean (declaration OMA.S_mo_118879.main)
-- Credit: @sambabob
-- Witness from the assignment scout: two positive multiples of the distance to the boundary.

open Set

private theorem rightTangent : (1 : ℝ) ∈ posTangentConeAt (Ici 0) 0 := by
  have h : (1 : ℝ) - 0 ∈ posTangentConeAt (Ici 0) 0 :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Ici (0 : ℝ)).segment_subset
      (by simp) (by norm_num))
  simpa using h

private theorem leftTangent : (-1 : ℝ) ∈ posTangentConeAt (Iic 0) 0 := by
  have h : (-1 : ℝ) - 0 ∈ posTangentConeAt (Iic 0) 0 :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Iic (0 : ℝ)).segment_subset
      (by simp) (by norm_num))
  simpa using h

private def depth (x : ℝ) : ℝ := 1 - |x|

private def tent (a x : ℝ) : ℝ := a * depth x

private theorem tent_tests_at_zero {a : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ 0) :
    (IsLocalMax (fun y => tent a y - φ y) 0 → ‖fderiv ℝ φ 0‖ ≤ a) ∧
      ¬ IsLocalMin (fun y => tent a y - φ y) 0 := by
  have habsRight : HasDerivWithinAt (fun y : ℝ => |y|) 1 (Ici 0) 0 :=
    (hasDerivWithinAt_id _ _).congr_of_mem (fun _ hy => abs_of_nonneg hy) self_mem_Ici
  have habsLeft : HasDerivWithinAt (fun y : ℝ => |y|) (-1) (Iic 0) 0 :=
    (hasDerivWithinAt_neg _ _).congr_of_mem (fun _ hy => abs_of_nonpos hy) self_mem_Iic
  have hRight : HasDerivWithinAt (fun y => tent a y - φ y) (-a - deriv φ 0) (Ici 0) 0 := by
    simpa [tent, depth, Pi.sub_def] using
      ((habsRight.const_sub 1).const_mul a).sub hφ.hasDerivAt.hasDerivWithinAt
  have hLeft : HasDerivWithinAt (fun y => tent a y - φ y) (a - deriv φ 0) (Iic 0) 0 := by
    simpa [tent, depth, Pi.sub_def] using
      ((habsLeft.const_sub 1).const_mul a).sub hφ.hasDerivAt.hasDerivWithinAt
  constructor
  · intro hmax
    have hr : -a - deriv φ 0 ≤ 0 := by
      simpa using (hmax.on (Ici 0)).hasFDerivWithinAt_nonpos hRight.hasFDerivWithinAt rightTangent
    have hl : 0 ≤ a - deriv φ 0 := by
      simpa using (hmax.on (Iic 0)).hasFDerivWithinAt_nonpos hLeft.hasFDerivWithinAt leftTangent
    rw [hφ.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton,
      Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  · intro hmin
    have hr : 0 ≤ -a - deriv φ 0 := by
      simpa using (hmin.on (Ici 0)).hasFDerivWithinAt_nonneg hRight.hasFDerivWithinAt rightTangent
    have hl : a - deriv φ 0 ≤ 0 := by
      simpa using (hmin.on (Iic 0)).hasFDerivWithinAt_nonneg hLeft.hasFDerivWithinAt leftTangent
    linarith

private theorem tent_derivative_off_peak (a : ℝ) {x : ℝ} (hx : x ≠ 0) (ha : 0 < a) :
    ∃ m, HasDerivAt (tent a) m x ∧ |m| = a := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · refine ⟨a, ?_, abs_of_pos ha⟩
    change HasDerivAt (fun y : ℝ => a * (1 - |y|)) a x
    simpa only [neg_neg, mul_one] using ((hasDerivAt_abs_neg hx).const_sub 1).const_mul a
  · refine ⟨-a, ?_, by simp [abs_of_pos ha]⟩
    change HasDerivAt (fun y : ℝ => a * (1 - |y|)) (-a) x
    simpa only [mul_neg, mul_one] using ((hasDerivAt_abs_pos hx).const_sub 1).const_mul a

private theorem tent_tests_off_peak {a x : ℝ} (ha : 0 < a) (hx : x ≠ 0) {φ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (h : IsLocalExtr (fun y => tent a y - φ y) x) :
    ‖fderiv ℝ φ x‖ = a := by
  obtain ⟨m, hm, habs⟩ := tent_derivative_off_peak a hx ha
  have hdiff : HasDerivAt (fun y => tent a y - φ y) (m - deriv φ x) x :=
    hm.sub hφ.hasDerivAt
  have heq : deriv φ x = m := by
    have hz := h.hasDerivAt_eq_zero hdiff
    linarith
  rw [hφ.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton,
    Real.norm_eq_abs, heq, habs]

private def interval : Set ℝ := Ioo (-1) 1

private noncomputable def rhs (x s : ℝ) : ℝ :=
  Real.exp (Real.log 2 * (s / depth x - 1))

private theorem depth_pos {x : ℝ} (hx : x ∈ interval) : 0 < depth x := by
  exact sub_pos.mpr (abs_lt.mpr hx)

private theorem rhs_strictMono {x : ℝ} (hx : x ∈ interval) : StrictMono (rhs x) := by
  intro s t hst
  apply Real.exp_lt_exp.mpr
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (div_lt_div_of_pos_right hst (depth_pos hx)) 1)
    (Real.log_pos (by norm_num))

private theorem tent_isSolution {a : ℝ} (ha : 0 < a)
    (hvalue : Real.exp (Real.log 2 * (a - 1)) = a) :
    OMA.S_mo_118879.IsDirichletSolution interval rhs (tent a) := by
  have hc : Continuous (tent a) :=
    continuous_const.mul (continuous_const.sub continuous_abs)
  refine ⟨hc.continuousOn, ?_, ?_⟩
  · intro x hx
    rw [interval, frontier_Ioo (by norm_num : (-1 : ℝ) < 1)] at hx
    rcases (show x = -1 ∨ x = 1 by simpa using hx) with rfl | rfl <;>
      norm_num [tent, depth]
  · intro x hx φ hφ
    have hv : rhs x (tent a x) = a := by
      unfold rhs tent
      rw [mul_div_cancel_right₀ a (depth_pos hx).ne', hvalue]
    have hd : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
    rw [hv]
    by_cases hz : x = 0
    · subst x
      obtain ⟨hmax, hmin⟩ := tent_tests_at_zero ha hd
      exact ⟨hmax, fun h => (hmin h).elim⟩
    · exact ⟨fun h => (tent_tests_off_peak ha hz hd (.inr h)).le,
        fun h => (tent_tests_off_peak ha hz hd (.inl h)).ge⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118879.main) := by
  intro hexists
  have hends : (-1 : ℝ) < 1 := by norm_num
  obtain ⟨u, _, hu⟩ := hexists ℝ interval isOpen_Ioo (Metric.isBounded_Ioo _ _)
    (isConnected_Ioo hends) rhs (fun _ _ _ => (Real.exp_pos _).le) (fun _ hx => rhs_strictMono hx)
  have hone : OMA.S_mo_118879.IsDirichletSolution interval rhs (tent 1) :=
    tent_isSolution (by norm_num) (by simp)
  have htwo : OMA.S_mo_118879.IsDirichletSolution interval rhs (tent 2) :=
    tent_isSolution (by norm_num) (by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, Real.exp_log (by norm_num)])
  have hz : (0 : ℝ) ∈ closure interval := subset_closure (by norm_num [interval])
  have heq : tent 1 0 = tent 2 0 := (hu _ hone hz).symm.trans (hu _ htwo hz)
  norm_num [tent, depth] at heq
