import OMAStatements.S_mo_302846

namespace OMA.P_mo_302846

open MeasureTheory Topology
open scoped ENNReal

/-- Nonlinear translation-invariant functional `u ↦ (∫ |u|)²` on `L¹(ℝ)`, proved well-defined
a.e., translation-invariant, and not representable as `∫⁻ f(u, u')` for any measurable
`f : ℝ × ℝ → ℝ≥0∞` (even over smooth compactly supported functions). -/
theorem solution_main : type_of% @OMA.S_mo_302846.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    simp only [OMA.S_mo_302846.functional]
    congr 2
    exact integral_congr_ae (huv.mono fun x hx => by simp [hx])
  · intro u z
    simp only [OMA.S_mo_302846.functional]
    congr 2
    exact integral_sub_right_eq_self (fun x => |u x|) z
  · rintro ⟨f, hf_meas, hf_eq⟩
    have h0 := hf_eq 0 contDiff_const HasCompactSupport.zero
    have h0_val : OMA.S_mo_302846.functional 0 = 0 := by simp [OMA.S_mo_302846.functional]
    have hconst : (fun x : ℝ => f ((0 : ℝ → ℝ) x, deriv (0 : ℝ → ℝ) x)) = fun _ => f (0, 0) := by
      ext x
      simp
    rw [h0_val, hconst, lintegral_const, Real.volume_univ] at h0
    have hf00 : f (0, 0) = 0 := by
      by_contra hne
      simp [hne] at h0
    let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let u₁ : ℝ → ℝ := φ
    let u₂ : ℝ → ℝ := fun x => φ (x - 10)
    have hu1_zero : ∀ x : ℝ, 2 ≤ |x| → u₁ x = 0 := fun x hx =>
      φ.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
    have hu2_zero : ∀ x : ℝ, 2 ≤ |x - 10| → u₂ x = 0 := fun x hx =>
      φ.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
    have hu1_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) u₁ := φ.contDiff (n := (⊤ : ℕ∞))
    have hu2_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) u₂ :=
      (φ.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const)
    have hu1_supp : HasCompactSupport u₁ := φ.hasCompactSupport
    have hu2_supp : HasCompactSupport u₂ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (8 : ℝ)) (b := 12)) ?_
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hmem
      have h2 : 2 ≤ |x - 10| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with hlt | hgt
        · exact le_trans (by linarith) (neg_le_abs (x - 10))
        · exact le_trans (by linarith) (le_abs_self (x - 10))
      exact hx (hu2_zero x h2)
    have hsum_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (u₁ + u₂) := hu1_cd.add hu2_cd
    have hsum_supp : HasCompactSupport (u₁ + u₂) := hu1_supp.add hu2_supp
    have hu1_ev0 : ∀ x : ℝ, 5 ≤ x → u₁ =ᶠ[𝓝 x] 0 := fun x hx =>
      Filter.mem_of_superset (Ioi_mem_nhds (by linarith : (2 : ℝ) < x)) fun y hy => by
        rw [Set.mem_Ioi] at hy
        exact hu1_zero y (by rw [abs_of_pos (by linarith)]; linarith)
    have hu2_ev0 : ∀ x : ℝ, x < 5 → u₂ =ᶠ[𝓝 x] 0 := fun x hx =>
      Filter.mem_of_superset (Iio_mem_nhds (by linarith : x < (8 : ℝ))) fun y hy => by
        rw [Set.mem_Iio] at hy
        exact hu2_zero y (by rw [abs_of_neg (by linarith : y - 10 < 0)]; linarith)
    have hpt_f : ∀ x : ℝ,
        f ((u₁ + u₂) x, deriv (u₁ + u₂) x) = f (u₁ x, deriv u₁ x) + f (u₂ x, deriv u₂ x) := by
      intro x
      by_cases hx : x < 5
      · have h2 : u₂ =ᶠ[𝓝 x] 0 := hu2_ev0 x hx
        have h2x : u₂ x = 0 := h2.eq_of_nhds
        have hd2 : deriv u₂ x = 0 := by rw [h2.deriv_eq]; simp
        have hsum_ev : (u₁ + u₂) =ᶠ[𝓝 x] u₁ := by
          filter_upwards [h2] with y hy
          simp [hy]
        rw [hsum_ev.eq_of_nhds, hsum_ev.deriv_eq, h2x, hd2, hf00, add_zero]
      · have hxge : 5 ≤ x := not_lt.mp hx
        have h1 : u₁ =ᶠ[𝓝 x] 0 := hu1_ev0 x hxge
        have h1x : u₁ x = 0 := h1.eq_of_nhds
        have hd1 : deriv u₁ x = 0 := by rw [h1.deriv_eq]; simp
        have hsum_ev : (u₁ + u₂) =ᶠ[𝓝 x] u₂ := by
          filter_upwards [h1] with y hy
          simp [hy]
        rw [hsum_ev.eq_of_nhds, hsum_ev.deriv_eq, h1x, hd1, hf00, zero_add]
    have hm1 : Measurable (fun x : ℝ => f (u₁ x, deriv u₁ x)) := by
      refine hf_meas.comp (Measurable.prodMk ?_ ?_)
      · exact (hu1_cd.continuous).measurable
      · exact (hu1_cd.continuous_deriv (by norm_cast)).measurable
    have hm2 : Measurable (fun x : ℝ => f (u₂ x, deriv u₂ x)) := by
      refine hf_meas.comp (Measurable.prodMk ?_ ?_)
      · exact (hu2_cd.continuous).measurable
      · exact (hu2_cd.continuous_deriv (by norm_cast)).measurable
    have hfunc_add : OMA.S_mo_302846.functional (u₁ + u₂) =
        OMA.S_mo_302846.functional u₁ + OMA.S_mo_302846.functional u₂ := by
      rw [hf_eq (u₁ + u₂) hsum_cd hsum_supp, hf_eq u₁ hu1_cd hu1_supp, hf_eq u₂ hu2_cd hu2_supp]
      simp_rw [hpt_f]
      exact lintegral_add_left hm1 _
    have hpt_abs : ∀ x : ℝ, |(u₁ + u₂) x| = |u₁ x| + |u₂ x| := by
      intro x
      by_cases hx : x < 5
      · have h2x : u₂ x = 0 := (hu2_ev0 x hx).eq_of_nhds
        simp [h2x]
      · have h1x : u₁ x = 0 := (hu1_ev0 x (not_lt.mp hx)).eq_of_nhds
        simp [h1x]
    have hu1_int : Integrable (fun x : ℝ => |u₁ x|) :=
      (hu1_cd.continuous.abs).integrable_of_hasCompactSupport (hu1_supp.comp_left abs_zero)
    have hu2_int : Integrable (fun x : ℝ => |u₂ x|) :=
      (hu2_cd.continuous.abs).integrable_of_hasCompactSupport (hu2_supp.comp_left abs_zero)
    set I : ℝ := ∫ x : ℝ, |u₁ x|
    have hI2 : (∫ x : ℝ, |u₂ x|) = I :=
      integral_sub_right_eq_self (fun x => |u₁ x|) 10
    have hIsum : (∫ x : ℝ, |(u₁ + u₂) x|) = 2 * I := by
      simp_rw [hpt_abs]
      rw [integral_add hu1_int hu2_int, hI2]
      ring
    have hI_pos : 0 < I := by
      have hge1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (1 : ℝ) ≤ |u₁ x| := by
        intro x hx
        have hmem : x ∈ Metric.closedBall (0 : ℝ) 1 := by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
          exact hx
        have h1 : u₁ x = 1 := φ.one_of_mem_closedBall hmem
        simp [h1]
      have hle_ind : (∫ x in Set.Icc (-1 : ℝ) 1, (1 : ℝ)) ≤
          ∫ x in Set.Icc (-1 : ℝ) 1, |u₁ x| :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          hu1_int.integrableOn measurableSet_Icc hge1
      have hle_full : ∫ x in Set.Icc (-1 : ℝ) 1, |u₁ x| ≤ I :=
        setIntegral_le_integral hu1_int (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      have hval1 : (∫ x in Set.Icc (-1 : ℝ) 1, (1 : ℝ)) = 2 := by
        simp [Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        norm_num
      linarith
    have hfunc_1 : OMA.S_mo_302846.functional u₁ = ENNReal.ofReal (I ^ 2) := rfl
    have hfunc_2 : OMA.S_mo_302846.functional u₂ = ENNReal.ofReal (I ^ 2) := by
      simp [OMA.S_mo_302846.functional, hI2]
    have hfunc_s : OMA.S_mo_302846.functional (u₁ + u₂) = ENNReal.ofReal ((2 * I) ^ 2) := by
      rw [OMA.S_mo_302846.functional, hIsum]
    rw [hfunc_s, hfunc_1, hfunc_2] at hfunc_add
    have hc : (4 : ℝ) * I ^ 2 = (2 : ℝ) * I ^ 2 := by
      have h1 : (2 * I) ^ 2 = 4 * I ^ 2 := by ring
      rw [h1, ← ENNReal.ofReal_add (sq_nonneg I) (sq_nonneg I)] at hfunc_add
      have heq := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hfunc_add
      linarith
    nlinarith

end OMA.P_mo_302846

theorem OMA.solution : type_of% @OMA.S_mo_302846.main :=
  OMA.P_mo_302846.solution_main
