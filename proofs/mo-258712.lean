import OMAStatements.S_mo_258712

open MeasureTheory OMA.S_mo_258712

theorem OMA.solution : type_of% @OMA.S_mo_258712.main := by
  rintro ⟨C, hC, h⟩
  let a : Plane := EuclideanSpace.single 0 2
  have ha : ‖a‖ = 2 := by simp [a]
  let f : ContDiffBump a := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hf0 : f a = 1 := f.one_of_mem_closedBall (by
    simp [Metric.mem_closedBall, show f.rIn = 1 / 2 from rfl])
  have hnorm (x : Plane) (hx : f x ≠ 0) : 1 ≤ ‖x‖ := by
    have hm : x ∈ Metric.ball a f.rOut := f.support_eq ▸ hx
    have hm' : ‖a - x‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev, show f.rOut = 1 from rfl] using hm
    have htri := norm_add_le (a - x) x
    rw [sub_add_cancel, ha] at htri
    linarith
  let L : ℝ := ∫ x, f x ^ (6 : ℕ)
  have hL : 0 < L := by
    have hc : Continuous (fun x => f x ^ (6 : ℕ)) := f.continuous.pow 6
    have hs : HasCompactSupport (fun x => f x ^ (6 : ℕ)) := f.hasCompactSupport.comp_left (g := fun z : ℝ => z ^ (6 : ℕ)) (by norm_num)
    exact integral_pos_of_integrable_nonneg_nonzero hc
      (hc.integrable_of_hasCompactSupport hs) (fun x => by positivity)
      (x := a) (by simp [hf0])
  let B : ℝ := (∫ x, ‖fderiv ℝ (f : Plane → ℝ) x‖ ^ 2) + ∫ x, f x ^ 2
  have hB : 0 ≤ B := add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  let y : ℝ := B / C + 1
  have hy : 0 < y := by dsimp [y]; positivity
  let r := Real.sqrt (y ^ 3 / L)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 * L = y ^ 3 := by
    rw [show r ^ 2 = y ^ 3 / L from Real.sq_sqrt (by positivity)]
    field_simp
  let w : Plane → ℝ := fun x => f (r⁻¹ • x)
  have hw : ContDiff ℝ (⊤ : ℕ∞) w :=
    f.contDiff.comp (contDiff_id.const_smul _)
  have hws : HasCompactSupport w :=
    f.hasCompactSupport.comp_homeomorph (Homeomorph.smul (Units.mk0 r⁻¹ (by positivity)))
  have scale (g : Plane → ℝ) : (∫ x, g (r⁻¹ • x)) = r ^ 2 * ∫ x, g x := by
    simpa [smul_eq_mul] using
      (Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane) g hr.le)
  have hgrad : (∫ x, ‖fderiv ℝ w x‖ ^ 2) = ∫ x, ‖fderiv ℝ (f : Plane → ℝ) x‖ ^ 2 := by
    simp_rw [w, fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), mul_pow]
    rw [integral_const_mul, scale (fun x => ‖fderiv ℝ (f : Plane → ℝ) x‖ ^ 2)]
    field_simp
  have hws2 : HasCompactSupport (fun x => w x ^ 2) :=
    hws.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num)
  have hweight : (∫ x, w x ^ 2 / (1 + ‖x‖ ^ 2)) ≤ ∫ x, f x ^ 2 := by
    have hi : Integrable (fun x => w x ^ 2 / (1 + ‖x‖ ^ 2)) volume := by
      have hc : Continuous (fun x => w x ^ 2 / (1 + ‖x‖ ^ 2)) :=
        (hw.continuous.pow 2).div (continuous_const.add (continuous_norm.pow 2))
          (fun x => by positivity)
      apply hc.integrable_of_hasCompactSupport
      simp_rw [div_eq_mul_inv]
      exact hws2.mul_right
    have hj : Integrable (fun x => (r ^ 2)⁻¹ * w x ^ 2) volume :=
      ((hw.continuous.pow 2).integrable_of_hasCompactSupport hws2).const_mul _
    calc
      (∫ x, w x ^ 2 / (1 + ‖x‖ ^ 2)) ≤ ∫ x, (r ^ 2)⁻¹ * w x ^ 2 := by
        refine integral_mono hi hj fun x => ?_
        by_cases hx : w x = 0
        · simp [hx]
        · have hnx := hnorm (r⁻¹ • x) hx
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_eq_div,
            le_div_iff₀ hr, one_mul] at hnx
          have hden : r ^ 2 ≤ 1 + ‖x‖ ^ 2 := by nlinarith
          rw [mul_comm, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
      _ = ∫ x, f x ^ 2 := by
        rw [integral_const_mul]
        change (r ^ 2)⁻¹ * (∫ x, (fun z => f z ^ 2) (r⁻¹ • x)) = _
        rw [scale (fun z => f z ^ 2)]
        field_simp
  have hLw : (∫ x, w x ^ (6 : ℕ)) = y ^ 3 := by
    change (∫ x, (fun z => f z ^ (6 : ℕ)) (r⁻¹ • x)) = _
    rw [scale (fun z => f z ^ (6 : ℕ))]
    exact hr2
  have hroot : (y ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = y := by
    rw [← Real.rpow_natCast_mul hy.le]
    norm_num
  have hbound := h w hw hws
  rw [hLw, hroot, hgrad] at hbound
  have hCy : C * y = B + C := by dsimp [y]; field_simp
  have := hbound.trans (add_le_add le_rfl hweight)
  change C * y ≤ B at this
  linarith
