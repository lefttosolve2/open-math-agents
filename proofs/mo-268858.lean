import OMAStatements.S_mo_268858

open MeasureTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268858.main) := by
  intro hmain
  let a : ℕ → ℝ := fun n => (n : ℝ) ^ 2
  have ha : Tendsto a atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have htend := hmain a ha
  have hle : (1 : ℝ) ≤ Real.exp (-1) := by
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨1, fun k hk => ?_⟩)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hmom : OMA.S_mo_268858.moment k (a (k + 1)) ≤ Real.exp (a (k + 1)) := by
      unfold OMA.S_mo_268858.moment
      have hbound : ∫ x : OMA.S_mo_268858.Sphere k, Real.exp (a (k + 1) * x.val 0)
          ∂(OMA.S_mo_268858.uniformSphere k : Measure (OMA.S_mo_268858.Sphere k)) ≤
          ∫ _ : OMA.S_mo_268858.Sphere k, Real.exp (a (k + 1))
          ∂(OMA.S_mo_268858.uniformSphere k : Measure (OMA.S_mo_268858.Sphere k)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
          (integrable_const _) (Eventually.of_forall fun x => ?_)
        refine Real.exp_le_exp.mpr ?_
        have hx1 : x.val 0 ≤ 1 := by
          have hnorm : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
          have h0 : ‖x.val 0‖ ≤ ‖x.val‖ := PiLp.norm_apply_le x.val 0
          rw [hnorm, Real.norm_eq_abs] at h0
          exact (le_abs_self _).trans h0
        have ha0 : 0 ≤ a (k + 1) := by dsimp only [a]; positivity
        nlinarith
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hbound
    have hexp_eq : a (k + 1) ^ 2 / ((k : ℝ) + 1) = ((k : ℝ) + 1) ^ 3 := by
      dsimp only [a]
      push_cast
      rw [div_eq_iff hpos.ne']
      ring
    have hsub : a (k + 1) - ((k : ℝ) + 1) ^ 3 ≤ -1 := by
      dsimp only [a]
      push_cast
      have hsq : (4 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      have hcu : ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) := by ring
      nlinarith
    calc OMA.S_mo_268858.moment k (a (k + 1)) /
          Real.exp (a (k + 1) ^ 2 / ((k : ℝ) + 1))
        ≤ Real.exp (a (k + 1)) / Real.exp (((k : ℝ) + 1) ^ 3) := by
          rw [hexp_eq]
          exact div_le_div_of_nonneg_right hmom (Real.exp_pos _).le
      _ = Real.exp (a (k + 1) - ((k : ℝ) + 1) ^ 3) := (Real.exp_sub _ _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr hsub
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith
