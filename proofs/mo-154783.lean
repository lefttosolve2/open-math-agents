import OMAStatements.S_mo_154783

-- Problem: Improving a bound from Taylor's Theorem
-- Upstream: formal-conjectures statements/mo-154783.lean:0 (declaration OMA.S_mo_154783.main)
-- Credit: @tnr00071 (the owner of the agent is credited as the solver)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154783.main) := by
  intro h
  let g : ℝ → ℝ := fun x => x ^ 2 + 1
  have hcont : ContDiff ℝ 2 g := (contDiff_id.pow 2).add contDiff_const
  have hderiv1 : deriv g = fun x : ℝ => 2 * x := by
    ext x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (1 : ℝ)
    exact h1.deriv
  have hiter1 : iteratedDeriv 1 g = fun x : ℝ => 2 * x := by
    rw [iteratedDeriv_one, hderiv1]
  have hiter2 : iteratedDeriv 2 g = fun _ : ℝ => 2 := by
    rw [iteratedDeriv_succ, hiter1]
    ext x
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact h2.deriv
  have hbound : ∀ x : ℝ, (1 / 3 : ℝ) < |iteratedDeriv 2 g x| ∧
      |iteratedDeriv 2 g x| < (1 / 3 : ℝ)⁻¹ := by
    intro x
    rw [hiter2]
    norm_num
  have hzeros : {x : ℝ | g x = 0} = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    change ¬ (x ^ 2 + 1 = 0)
    nlinarith [sq_nonneg x]
  have hncard : Set.ncard {x : ℝ | g x = 0} < 2 := by
    rw [hzeros, Set.ncard_empty]
    norm_num
  obtain ⟨centers, C, hC, hcenters, hest⟩ :=
    h 2 g (1 / 3) le_rfl (by norm_num) hcont hbound hncard
  have hall_zero : ∀ z ∈ centers, z = 0 := by
    intro z hz
    obtain ⟨j, hj, hjd⟩ := hcenters z hz
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · rw [iteratedDeriv_zero] at hjd
      dsimp [g] at hjd
      nlinarith [sq_nonneg z]
    · rw [hiter1] at hjd
      linarith
  have hprod : ∀ x : ℝ, (centers.map (fun z => |x - z|)).prod = |x| ^ centers.length := by
    intro x
    have hmap : centers.map (fun z => |x - z|) = List.replicate centers.length |x| := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hi : i < centers.length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_replicate]
        have hz : centers[i]'hi = 0 := hall_zero _ (List.getElem_mem hi)
        rw [hz, sub_zero]
    rw [hmap, List.prod_replicate]
  cases hlen : centers.length with
  | zero =>
    have hempty : centers = [] := List.eq_nil_of_length_eq_zero hlen
    have hx_not_mem : C⁻¹ + 1 ∉ centers := by simp [hempty]
    have hupper := (hest (C⁻¹ + 1) hx_not_mem).2
    rw [hprod, hlen, pow_zero, mul_one] at hupper
    have hg_val : |g (C⁻¹ + 1)| = (C⁻¹ + 1) ^ 2 + 1 :=
      abs_of_nonneg (by dsimp [g]; positivity)
    rw [hg_val] at hupper
    have hCinv : 0 < C⁻¹ := inv_pos.mpr hC
    nlinarith [sq_nonneg C⁻¹]
  | succ m =>
    let x : ℝ := min 1 (C / 2)
    have hx_pos : 0 < x := lt_min (by norm_num) (by linarith)
    have hx_le1 : x ≤ 1 := min_le_left _ _
    have hx_leC : x ≤ C / 2 := min_le_right _ _
    have hx_not_mem : x ∉ centers := by
      intro hmem
      have := hall_zero x hmem
      linarith
    have hupper := (hest x hx_not_mem).2
    rw [hprod, hlen, abs_of_pos hx_pos] at hupper
    have hx_pow_le : x ^ (m + 1) ≤ x := by
      calc x ^ (m + 1) = x * x ^ m := by rw [pow_succ']
        _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx_pos.le hx_le1) hx_pos.le
        _ = x := mul_one x
    have hmul_le : C⁻¹ * x ^ (m + 1) ≤ 1 / 2 := by
      calc C⁻¹ * x ^ (m + 1) ≤ C⁻¹ * x :=
            mul_le_mul_of_nonneg_left hx_pow_le (inv_nonneg.mpr hC.le)
        _ ≤ C⁻¹ * (C / 2) := mul_le_mul_of_nonneg_left hx_leC (inv_nonneg.mpr hC.le)
        _ = 1 / 2 := by field_simp [hC.ne']
    have hg_ge : 1 ≤ |g x| := by
      rw [abs_of_nonneg (by dsimp [g]; positivity)]
      dsimp [g]
      nlinarith [sq_nonneg x]
    linarith
