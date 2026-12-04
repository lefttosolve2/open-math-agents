import OMAStatements.S_mo_151101

-- Problem: MathOverflow 151101 — Maximizing an integral over a convex region
-- Upstream: statements/mo-151101.lean (declaration OMA.S_mo_151101.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

open MeasureTheory
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_151101.main := by
  intro C hCcomp hCconv h0C hvolC R hR hCR a b f hf_nn hf_int hf_sum
  set A : ℝ := max a 0
  set B0 : ℝ := max b 0
  set B : ℝ := B0 * R
  have hA_nn : 0 ≤ A := le_max_right a 0
  have hB0_nn : 0 ≤ B0 := le_max_right b 0
  have hB_nn : 0 ≤ B := mul_nonneg hB0_nn hR
  have hCmeas : MeasurableSet C := hCcomp.isClosed.measurableSet
  have hvol_real : volume.real C = 1 := by
    rw [Measure.real, hvolC, ENNReal.toReal_one]
  have hfinC : volume C ≠ ⊤ := by rw [hvolC]; exact ENNReal.one_ne_top
  have hconst_int : ∀ c : ℝ, IntegrableOn (fun _ : OMA.S_mo_151101.Plane => c) C := fun c =>
    integrableOn_const (hs := hfinC)
  -- Integrability of the LHS integrand on C
  have hsqrt_int : IntegrableOn (fun x => a * Real.sqrt (f x)) C := by
    have h1 : IntegrableOn (fun x => Real.sqrt (f x)) C := by
      refine Integrable.mono' ((hconst_int 1).add hf_int)
        (Real.continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable) ?_
      filter_upwards [hf_nn] with x hfx
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      dsimp only [Pi.add_apply]
      have hsq : (Real.sqrt (f x) - 1) ^ 2 ≥ 0 := sq_nonneg _
      have : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hfx
      nlinarith
    exact h1.const_mul a
  have hnorm_int : IntegrableOn (fun x => b * ‖x‖ * f x) C := by
    refine Integrable.mono' (hf_int.const_mul (|b| * R)) ?_ ?_
    · exact ((continuous_const.mul continuous_norm).aestronglyMeasurable.mul
        hf_int.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem hCmeas, hf_nn] with x hxC hfx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg x), abs_of_nonneg hfx]
      have hxR : ‖x‖ ≤ R := hCR x hxC
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxR (abs_nonneg b)) hfx
  have hlhs_int : IntegrableOn (fun x => a * Real.sqrt (f x) + b * ‖x‖ * f x) C :=
    hsqrt_int.add hnorm_int
  -- Case 1: A = 0
  by_cases hA0 : A = 0
  · have ha_le : a ≤ 0 := hA0 ▸ le_max_left a 0
    have hpt : (fun x => a * Real.sqrt (f x) + b * ‖x‖ * f x) ≤ᵐ[volume.restrict C]
        fun x => B * f x := by
      filter_upwards [ae_restrict_mem hCmeas, hf_nn] with x hxC hfx
      have h1 : a * Real.sqrt (f x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha_le (Real.sqrt_nonneg _)
      have h2 : b * ‖x‖ ≤ B := by
        calc b * ‖x‖ ≤ B0 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left b 0) (norm_nonneg x)
          _ ≤ B0 * R := mul_le_mul_of_nonneg_left (hCR x hxC) hB0_nn
      have h3 : b * ‖x‖ * f x ≤ B * f x := mul_le_mul_of_nonneg_right h2 hfx
      linarith
    have hle := setIntegral_mono_ae_restrict hlhs_int (hf_int.const_mul B) hpt
    rw [integral_const_mul, hf_sum, mul_one] at hle
    rw [hA0]
    simpa using hle
  -- Case 2: B = 0
  · by_cases hB0_zero : B = 0
    · have hpt : (fun x => a * Real.sqrt (f x) + b * ‖x‖ * f x) ≤ᵐ[volume.restrict C]
          fun x => A / 2 + A / 2 * f x := by
        filter_upwards [ae_restrict_mem hCmeas, hf_nn] with x hxC hfx
        have hsq : (Real.sqrt (f x) - 1) ^ 2 ≥ 0 := sq_nonneg _
        have hsqrt_le : Real.sqrt (f x) ≤ 1 / 2 + f x / 2 := by
          have : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hfx
          nlinarith
        have h1 : a * Real.sqrt (f x) ≤ A * (1 / 2 + f x / 2) := by
          calc a * Real.sqrt (f x) ≤ A * Real.sqrt (f x) :=
                mul_le_mul_of_nonneg_right (le_max_left a 0) (Real.sqrt_nonneg _)
            _ ≤ A * (1 / 2 + f x / 2) := mul_le_mul_of_nonneg_left hsqrt_le hA_nn
        have h2 : b * ‖x‖ ≤ 0 := by
          calc b * ‖x‖ ≤ B0 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left b 0) (norm_nonneg x)
            _ ≤ B0 * R := mul_le_mul_of_nonneg_left (hCR x hxC) hB0_nn
            _ = 0 := hB0_zero
        have h3 : b * ‖x‖ * f x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2 hfx
        linarith
      have hrhs_int : IntegrableOn (fun x => A / 2 + A / 2 * f x) C :=
        (hconst_int (A / 2)).add (hf_int.const_mul (A / 2))
      have hle := setIntegral_mono_ae_restrict hlhs_int hrhs_int hpt
      rw [integral_add (hconst_int (A / 2)) (hf_int.const_mul (A / 2)),
        setIntegral_const, smul_eq_mul, hvol_real, integral_const_mul, hf_sum] at hle
      rw [hB0_zero]
      simp only [add_zero, mul_zero, zero_div, sub_zero]
      linarith
    -- Case 3: A > 0 and B > 0
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0_zero)
      have hAB_pos : 0 < A + B := by linarith
      -- Define half-sized copy C2 = (1/2) • C
      let C2 : Set OMA.S_mo_151101.Plane := (1 / 2 : ℝ) • C
      have hC2_sub : C2 ⊆ C := by
        rintro _ ⟨y, hyC, rfl⟩
        have hcomb : (1 / 2 : ℝ) • (0 : OMA.S_mo_151101.Plane) + (1 / 2 : ℝ) • y ∈ C :=
          hCconv h0C hyC (by positivity) (by positivity) (by norm_num)
        simpa using hcomb
      have hC2_comp : IsCompact C2 := by
        change IsCompact ((fun x : OMA.S_mo_151101.Plane => (1 / 2 : ℝ) • x) '' C)
        exact hCcomp.image (continuous_const_smul (1 / 2 : ℝ))
      have hC2_meas : MeasurableSet C2 := hC2_comp.isClosed.measurableSet
      have hC2_norm : ∀ x ∈ C2, ‖x‖ ≤ R / 2 := by
        rintro _ ⟨y, hyC, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have := hCR y hyC
        linarith
      have hvolC2 : volume C2 = ENNReal.ofReal (1 / 4 : ℝ) := by
        have hsmul := Measure.addHaar_smul (volume : Measure OMA.S_mo_151101.Plane) (1 / 2 : ℝ) C
        have hdim : Module.finrank ℝ OMA.S_mo_151101.Plane = 2 := by simp [OMA.S_mo_151101.Plane]
        rw [hdim, hvolC, mul_one] at hsmul
        change volume ((1 / 2 : ℝ) • C) = ENNReal.ofReal (1 / 4 : ℝ)
        rw [hsmul]
        congr 1
        norm_num
      have hvolC2_real : volume.real C2 = 1 / 4 := by
        rw [Measure.real, hvolC2, ENNReal.toReal_ofReal (by positivity)]
      have hvolDiff_real : volume.real (C \ C2) = 3 / 4 := by
        rw [Measure.real, measure_sdiff hC2_sub hC2_meas.nullMeasurableSet
          (by rw [hvolC2]; exact ENNReal.ofReal_ne_top), hvolC, hvolC2]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      -- Piecewise constant upper bound function
      let c1 : ℝ := A ^ 2 / (2 * (A + B))
      let c2 : ℝ := A / 2
      let w : OMA.S_mo_151101.Plane → ℝ :=
        fun x => C2.indicator (fun _ => c1) x + (C \ C2).indicator (fun _ => c2) x
      let g : OMA.S_mo_151101.Plane → ℝ := fun x => w x + (A / 2 + B) * f x
      have hw_int : IntegrableOn w C := by
        have h1 : IntegrableOn (C2.indicator fun _ => c1) C :=
          (hconst_int c1).indicator hC2_meas
        have h2 : IntegrableOn ((C \ C2).indicator fun _ => c2) C :=
          (hconst_int c2).indicator (hCmeas.diff hC2_meas)
        exact h1.add h2
      have hg_int : IntegrableOn g C := hw_int.add (hf_int.const_mul (A / 2 + B))
      have hpt : (fun x => a * Real.sqrt (f x) + b * ‖x‖ * f x) ≤ᵐ[volume.restrict C] g := by
        filter_upwards [ae_restrict_mem hCmeas, hf_nn] with x hxC hfx
        have hsqf : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hfx
        by_cases hx2 : x ∈ C2
        · have hxnd : x ∉ C \ C2 := fun h => h.2 hx2
          have hwx : w x = c1 := by simp [w, hx2, hxnd]
          have hgx : g x = c1 + (A / 2 + B) * f x := by simp [g, hwx]
          rw [hgx]
          set t1 : ℝ := A / (A + B)
          have ht1_pos : 0 < t1 := div_pos hA_pos hAB_pos
          have hsq : (Real.sqrt (f x) - t1) ^ 2 ≥ 0 := sq_nonneg _
          have hsqrt_le : Real.sqrt (f x) ≤ t1 / 2 + f x / (2 * t1) := by
            have h2t : 0 < 2 * t1 := by positivity
            rw [← sub_nonneg]
            have : t1 / 2 + f x / (2 * t1) - Real.sqrt (f x) =
                (Real.sqrt (f x) - t1) ^ 2 / (2 * t1) := by
              field_simp [ne_of_gt ht1_pos]
              nlinarith [hsqf]
            rw [this]
            positivity
          have h1 : a * Real.sqrt (f x) ≤ A * (t1 / 2 + f x / (2 * t1)) := by
            calc a * Real.sqrt (f x) ≤ A * Real.sqrt (f x) :=
                  mul_le_mul_of_nonneg_right (le_max_left a 0) (Real.sqrt_nonneg _)
              _ ≤ A * (t1 / 2 + f x / (2 * t1)) := mul_le_mul_of_nonneg_left hsqrt_le hA_nn
          have h2 : b * ‖x‖ ≤ B / 2 := by
            calc b * ‖x‖ ≤ B0 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left b 0) (norm_nonneg x)
              _ ≤ B0 * (R / 2) := mul_le_mul_of_nonneg_left (hC2_norm x hx2) hB0_nn
              _ = B / 2 := by dsimp only [B]; ring
          have h3 : b * ‖x‖ * f x ≤ (B / 2) * f x := mul_le_mul_of_nonneg_right h2 hfx
          have hident : A * (t1 / 2 + f x / (2 * t1)) + (B / 2) * f x = c1 + (A / 2 + B) * f x := by
            dsimp only [t1, c1]
            field_simp [ne_of_gt hA_pos, ne_of_gt hAB_pos]
            ring
          linarith
        · have hxd : x ∈ C \ C2 := ⟨hxC, hx2⟩
          have hwx : w x = c2 := by simp [w, hx2, hxd]
          have hgx : g x = c2 + (A / 2 + B) * f x := by simp [g, hwx]
          rw [hgx]
          have hsq : (Real.sqrt (f x) - 1) ^ 2 ≥ 0 := sq_nonneg _
          have hsqrt_le : Real.sqrt (f x) ≤ 1 / 2 + f x / 2 := by nlinarith [hsqf]
          have h1 : a * Real.sqrt (f x) ≤ A * (1 / 2 + f x / 2) := by
            calc a * Real.sqrt (f x) ≤ A * Real.sqrt (f x) :=
                  mul_le_mul_of_nonneg_right (le_max_left a 0) (Real.sqrt_nonneg _)
              _ ≤ A * (1 / 2 + f x / 2) := mul_le_mul_of_nonneg_left hsqrt_le hA_nn
          have h2 : b * ‖x‖ ≤ B := by
            calc b * ‖x‖ ≤ B0 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left b 0) (norm_nonneg x)
              _ ≤ B0 * R := mul_le_mul_of_nonneg_left (hCR x hxC) hB0_nn
          have h3 : b * ‖x‖ * f x ≤ B * f x := mul_le_mul_of_nonneg_right h2 hfx
          have hident : A * (1 / 2 + f x / 2) + B * f x = c2 + (A / 2 + B) * f x := by
            dsimp only [c2]; ring
          linarith
      have hle := setIntegral_mono_ae_restrict hlhs_int hg_int hpt
      have hint_g : ∫ x in C, g x = c1 * (1 / 4) + c2 * (3 / 4) + (A / 2 + B) := by
        have h1 : ∫ x in C, C2.indicator (fun _ => c1) x = c1 * (1 / 4) := by
          rw [setIntegral_indicator hC2_meas, Set.inter_eq_right.mpr hC2_sub,
            setIntegral_const, smul_eq_mul, hvolC2_real, mul_comm]
        have h2 : ∫ x in C, (C \ C2).indicator (fun _ => c2) x = c2 * (3 / 4) := by
          rw [setIntegral_indicator (hCmeas.diff hC2_meas),
            Set.inter_eq_right.mpr Set.sdiff_subset,
            setIntegral_const, smul_eq_mul, hvolDiff_real, mul_comm]
        have hw_eval : ∫ x in C, w x = c1 * (1 / 4) + c2 * (3 / 4) := by
          dsimp only [w]
          rw [integral_add ((hconst_int c1).indicator hC2_meas)
            ((hconst_int c2).indicator (hCmeas.diff hC2_meas)), h1, h2]
        dsimp only [g]
        rw [integral_add hw_int (hf_int.const_mul (A / 2 + B)), hw_eval, integral_const_mul, hf_sum, mul_one]
      rw [hint_g] at hle
      have hrhs_eq : c1 * (1 / 4) + c2 * (3 / 4) + (A / 2 + B) = A + B - A * B / (8 * (A + B)) := by
        dsimp only [c1, c2]
        field_simp [ne_of_gt hAB_pos]
        ring
      linarith
