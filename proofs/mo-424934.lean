import OMAStatements.S_mo_424934

namespace OMA.P_mo_424934

open OMA.S_mo_424934 MeasureTheory

theorem solution : type_of% @OMA.S_mo_424934.main := by
  intro X H _ _ _ _ _ P _ J hJae hJinj T hTval hTcomp
  constructor
  · rintro ⟨C, hCpos, hC⟩
    have hadj : ∀ (f : Lp ℝ 2 P) (h : H), @inner ℝ H _ (T f) h = @inner ℝ (Lp ℝ 2 P) _ f (J h) := by
      intro f
      let L₁ : H →L[ℝ] ℝ := innerSL ℝ (T f)
      let L₂ : H →L[ℝ] ℝ := (innerSL ℝ f).comp J
      have heq_ker : ∀ (x : X) (v : ℝ), L₁ (RKHS.kerFun H x v) = L₂ (RKHS.kerFun H x v) := by
        intro x v
        have hv : RKHS.kerFun H x v = v • RKHS.kerFun H x 1 := by
          rw [← map_smul, smul_eq_mul, mul_one]
        rw [hv, map_smul, map_smul]
        congr 1
        dsimp only [L₁, L₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        rw [RKHS.inner_kerFun]
        have hlhs : @inner ℝ ℝ _ ((T f) x) (1 : ℝ) = (T f) x := by simp
        rw [hlhs, hTval f x, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hJae (RKHS.kerFun H x 1)] with y hy
        rw [hy, RKHS.kerFun_apply]
        have hsym : RKHS.kernel H y x (1 : ℝ) = RKHS.kernel H x y (1 : ℝ) := by
          have hH := (RKHS.isHermitian_kernel H).apply y x
          have h1 : @inner ℝ ℝ _ (RKHS.kernel H y x 1) 1 = @inner ℝ ℝ _ (RKHS.kernel H x y 1) 1 := by
            rw [RKHS.kernel_inner, real_inner_comm, ← RKHS.kernel_inner]
          simpa using h1
        rw [hsym]
        simp [mul_comm]
      have hsub : Submodule.span ℝ {RKHS.kerFun H x v | (x : X) (v : ℝ)} ≤ LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨x, v, rfl⟩
        exact heq_ker x v
      have hclosed : IsClosed (LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap : Set H) :=
        isClosed_eq L₁.continuous L₂.continuous
      have htop : (LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap) = ⊤ := by
        rw [eq_top_iff, ← RKHS.kerFun_dense (𝕜 := ℝ) (H := H)]
        exact hclosed.closure_subset_iff.mpr hsub
      intro h
      have hh : h ∈ LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap := by rw [htop]; trivial
      exact hh
    let S : H →L[ℝ] H := T.comp J
    have hScomp : IsCompactOperator (S : H → H) := hTcomp.comp_clm J
    have hSbound : ∀ h : H, ‖h‖ ≤ C ^ 2 * ‖S h‖ := by
      intro h
      have h1 : ‖J h‖ ^ 2 = @inner ℝ H _ (S h) h := by
        rw [show S h = T (J h) from rfl, hadj (J h) h, real_inner_self_eq_norm_sq]
      have h2 : @inner ℝ H _ (S h) h ≤ ‖S h‖ * ‖h‖ := real_inner_le_norm (S h) h
      have h3 : ‖h‖ ^ 2 ≤ C ^ 2 * ‖J h‖ ^ 2 := by
        have := hC h
        nlinarith [norm_nonneg h, norm_nonneg (J h)]
      by_cases hh0 : ‖h‖ = 0
      · rw [hh0]; positivity
      · have hhpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
        nlinarith
    have hball_compact : IsCompact (Metric.closedBall (0 : H) 1) := by
      rw [isCompact_iff_isSeqCompact]
      intro u hu
      have hK : IsCompact (closure (S '' Metric.closedBall (0 : H) 1)) :=
        hScomp.isCompact_closure_image_closedBall 1
      have hSu : ∀ n, S (u n) ∈ closure (S '' Metric.closedBall (0 : H) 1) := fun n =>
        subset_closure ⟨u n, hu n, rfl⟩
      obtain ⟨y, _, φ, hφ, hconv⟩ := hK.isSeqCompact hSu
      have hcauchyS : CauchySeq (fun n => S (u (φ n))) := hconv.cauchySeq
      have hcauchy : CauchySeq (u ∘ φ) := by
        rw [Metric.cauchySeq_iff] at hcauchyS ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hcauchyS (ε / C ^ 2) (div_pos hε (pow_pos hCpos 2))
        refine ⟨N, fun m hm n hn => ?_⟩
        have hdist : dist (u (φ m)) (u (φ n)) ≤ C ^ 2 * dist (S (u (φ m))) (S (u (φ n))) := by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub]
          exact hSbound (u (φ m) - u (φ n))
        have hlt := hN m hm n hn
        calc dist (u (φ m)) (u (φ n))
            ≤ C ^ 2 * dist (S (u (φ m))) (S (u (φ n))) := hdist
          _ < C ^ 2 * (ε / C ^ 2) := mul_lt_mul_of_pos_left hlt (pow_pos hCpos 2)
          _ = ε := by field_simp
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hxmem : x ∈ Metric.closedBall (0 : H) 1 :=
        Metric.isClosed_closedBall.mem_of_tendsto hx (Filter.Eventually.of_forall fun n => hu (φ n))
      exact ⟨x, hxmem, φ, hφ, hx⟩
    exact FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hball_compact
  · intro hfin
    rcases subsingleton_or_nontrivial H with hsub | hnontriv
    · refine ⟨1, zero_lt_one, fun f => ?_⟩
      rw [Subsingleton.elim f 0, norm_zero]
      positivity
    · obtain ⟨v, hv⟩ := exists_ne (0 : H)
      have hne : (Metric.sphere (0 : H) 1).Nonempty :=
        ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
      have hcomp : IsCompact (Metric.sphere (0 : H) 1) := isCompact_sphere 0 1
      have hcont : ContinuousOn (fun f : H => ‖J f‖) (Metric.sphere (0 : H) 1) :=
        (continuous_norm.comp J.continuous).continuousOn
      obtain ⟨f₀, hf₀mem, hf₀min⟩ := hcomp.exists_isMinOn hne hcont
      have hf₀ne : f₀ ≠ 0 := by
        intro h0
        rw [h0] at hf₀mem
        simp at hf₀mem
      have hmpos : 0 < ‖J f₀‖ := norm_pos_iff.mpr (fun h0 => hf₀ne (hJinj (by rwa [map_zero])))
      refine ⟨‖J f₀‖⁻¹, inv_pos.mpr hmpos, fun f => ?_⟩
      by_cases hf0 : f = 0
      · subst hf0; simp
      · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf0
        have hmem : ‖f‖⁻¹ • f ∈ Metric.sphere (0 : H) 1 := by
          simp [norm_smul, inv_mul_cancel₀ hfn.ne']
        have hle : ‖J f₀‖ ≤ ‖J (‖f‖⁻¹ • f)‖ := hf₀min hmem
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn.le)] at hle
        have hmul : ‖f‖ * ‖J f₀‖ ≤ ‖J f‖ := by
          have := mul_le_mul_of_nonneg_left hle hfn.le
          rwa [← mul_assoc, mul_inv_cancel₀ hfn.ne', one_mul] at this
        have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hmpos.le)
        calc ‖f‖ = ‖J f₀‖⁻¹ * (‖f‖ * ‖J f₀‖) := by field_simp
          _ ≤ ‖J f₀‖⁻¹ * ‖J f‖ := this

end OMA.P_mo_424934

theorem OMA.solution : type_of% @OMA.S_mo_424934.main :=
  OMA.P_mo_424934.solution
