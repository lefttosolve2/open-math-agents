import OMAStatements.S_mo_424934

namespace OMA.P_mo_424934

open MeasureTheory InnerProductSpace

universe u v

private lemma kernel_symm {X : Type u} {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (x y : X) : RKHS.kernel H x y (1 : ℝ) = RKHS.kernel H y x (1 : ℝ) := by
  have h1 : ⟪RKHS.kernel H x y (1 : ℝ), (1 : ℝ)⟫_ℝ = ⟪RKHS.kerFun H y 1, RKHS.kerFun H x 1⟫_ℝ :=
    RKHS.kernel_inner H x y 1 1
  have h2 : ⟪RKHS.kernel H y x (1 : ℝ), (1 : ℝ)⟫_ℝ = ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ :=
    RKHS.kernel_inner H y x 1 1
  have heq : ⟪RKHS.kernel H x y (1 : ℝ), (1 : ℝ)⟫_ℝ = ⟪RKHS.kernel H y x (1 : ℝ), (1 : ℝ)⟫_ℝ := by
    rw [h1, h2, real_inner_comm]
  simpa [Real.inner_apply] using heq

private lemma inner_T_eq_inner_J {X : Type u} {H : Type v}
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (P : Measure X)
    (J : H →L[ℝ] Lp ℝ 2 P)
    (hJ_ae : ∀ f : H, (J f : X → ℝ) =ᵐ[P] (f : X → ℝ))
    (T : Lp ℝ 2 P →L[ℝ] H)
    (hT : ∀ (f : Lp ℝ 2 P) (x : X), (T f) x = ∫ y, RKHS.kernel H x y (1 : ℝ) * f y ∂P)
    (g : Lp ℝ 2 P) (f : H) :
    ⟪T g, f⟫_ℝ = ⟪g, J f⟫_ℝ := by
  let K : Submodule ℝ H :=
    { carrier := {h : H | ⟪T g, h⟫_ℝ = ⟪g, J h⟫_ℝ}
      zero_mem' := by simp
      add_mem' := fun {h₁ h₂} hh₁ hh₂ => by
        simp only [Set.mem_ofPred_eq, map_add, inner_add_right] at hh₁ hh₂ ⊢
        linarith
      smul_mem' := fun c {h} hh => by
        simp only [Set.mem_ofPred_eq, map_smul, real_inner_smul_right] at hh ⊢
        rw [hh] }
  have hK_closed : IsClosed (K : Set H) :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner J.continuous)
  have hspan : Submodule.span ℝ {RKHS.kerFun H x v | (x : X) (v : ℝ)} ≤ K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, v, rfl⟩
    let kx := RKHS.kerFun H x (1 : ℝ)
    have hkx : kx ∈ K := by
      change ⟪T g, kx⟫_ℝ = ⟪g, J kx⟫_ℝ
      have hker_symm : ∀ y, RKHS.kernel H x y (1 : ℝ) = kx y := fun y => by
        rw [kernel_symm, ← RKHS.kerFun_apply]
      have h1 : ⟪T g, kx⟫_ℝ = (T g) x := by
        rw [RKHS.inner_kerFun, Real.inner_apply, mul_one]
      have h2 : (T g) x = ∫ y, (J kx) y * g y ∂P := by
        rw [hT g x]
        refine integral_congr_ae ?_
        filter_upwards [hJ_ae kx] with y hy
        rw [hker_symm y, hy]
      have h3 : ⟪g, J kx⟫_ℝ = ∫ y, (J kx) y * g y ∂P := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Real.inner_apply, mul_comm]
      exact h1.trans (h2.trans h3.symm)
    have hv : RKHS.kerFun H x v = v • kx := by
      simp [kx, ← map_smul, smul_eq_mul]
    rw [hv]
    exact K.smul_mem v hkx
  have htop : ⊤ ≤ K := by
    have hclosure := Submodule.topologicalClosure_minimal _ hspan hK_closed
    rwa [RKHS.kerFun_dense (𝕜 := ℝ) (H := H) (X := X) (V := ℝ)] at hclosure
  exact htop Submodule.mem_top

/-- Under a compact kernel integral operator `T` with `⟪T g, f⟫ = ⟪g, J f⟫` on the
dense span of reproducing kernels, `‖f‖ ≤ C * ‖J f‖` makes `‖f‖ ≤ C² * ‖T (J f)‖`,
forcing `closedBall 0 1` compact and `FiniteDimensional ℝ H`; conversely finite
dimensionality makes the unit sphere compact so continuous `‖J ·‖ > 0` attains a
positive minimum. -/
theorem solution_main : type_of% @OMA.S_mo_424934.main := by
  intro X H _ _ _ _ _ P _ J hJ_ae hJ_inj T hT hTcomp
  constructor
  · rintro ⟨C, hCpos, hC⟩
    have hTJ_bound : ∀ f : H, ‖f‖ ≤ C ^ 2 * ‖T (J f)‖ := by
      intro f
      by_cases hf0 : ‖f‖ = 0
      · rw [hf0]; positivity
      have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
      have hsq : ‖f‖ ^ 2 ≤ C ^ 2 * (‖T (J f)‖ * ‖f‖) := by
        calc
          ‖f‖ ^ 2 ≤ (C * ‖J f‖) ^ 2 := by
            gcongr
            exact hC f
          _ = C ^ 2 * ‖J f‖ ^ 2 := by ring
          _ = C ^ 2 * ⟪J f, J f⟫_ℝ := by rw [real_inner_self_eq_norm_sq]
          _ = C ^ 2 * ⟪T (J f), f⟫_ℝ := by rw [← inner_T_eq_inner_J P J hJ_ae T hT (J f) f]
          _ ≤ C ^ 2 * (‖T (J f)‖ * ‖f‖) := by
            gcongr
            exact real_inner_le_norm (T (J f)) f
      rw [sq] at hsq
      exact le_of_mul_le_mul_right (hsq.trans_eq (by ring)) hf_pos
    let S : H →L[ℝ] H := T.comp J
    have hScomp : IsCompactOperator (S : H → H) := hTcomp.comp_clm J
    obtain ⟨K, hKcomp, hKsub⟩ := hScomp.image_closedBall_subset_compact 1
    have hball_comp : IsCompact (Metric.closedBall (0 : H) 1) := by
      refine isCompact_iff_isSeqCompact.mpr fun u hu => ?_
      have hSuK : ∀ n, S (u n) ∈ K := fun n => hKsub ⟨u n, hu n, rfl⟩
      obtain ⟨y, _, φ, hφ_mono, hy⟩ := hKcomp.tendsto_subseq hSuK
      have hcS : CauchySeq (fun n => S (u (φ n))) := hy.cauchySeq
      have hcu : CauchySeq (fun n => u (φ n)) := by
        rw [Metric.cauchySeq_iff] at hcS ⊢
        intro ε hε
        let δ : ℝ := ε / (C ^ 2 + 1)
        have hδ : 0 < δ := by positivity
        obtain ⟨N, hN⟩ := hcS δ hδ
        refine ⟨N, fun m hm n hn => ?_⟩
        have hSdist : ‖S (u (φ m)) - S (u (φ n))‖ < δ := by
          simpa [dist_eq_norm] using hN m hm n hn
        calc
          dist (u (φ m)) (u (φ n)) = ‖u (φ m) - u (φ n)‖ := dist_eq_norm _ _
          _ ≤ C ^ 2 * ‖T (J (u (φ m) - u (φ n)))‖ := hTJ_bound _
          _ = C ^ 2 * ‖S (u (φ m)) - S (u (φ n))‖ := by
            simp only [S, ContinuousLinearMap.comp_apply, map_sub]
          _ ≤ C ^ 2 * δ := by gcongr
          _ < (C ^ 2 + 1) * δ := by nlinarith
          _ = ε := by dsimp [δ]; field_simp
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcu
      refine ⟨x, ?_, φ, hφ_mono, hx⟩
      exact Metric.isClosed_closedBall.mem_of_tendsto hx
        (Filter.Eventually.of_forall fun n => hu (φ n))
    have hid_comp : IsCompactOperator (_root_.id : H → H) :=
      ⟨Metric.closedBall 0 1, hball_comp, Metric.closedBall_mem_nhds 0 zero_lt_one⟩
    exact FiniteDimensional.of_isCompactOperator_id hid_comp
  · intro hfin
    rcases subsingleton_or_nontrivial H with hsub | hnontriv
    · refine ⟨1, zero_lt_one, fun f => ?_⟩
      have hf0 : f = 0 := Subsingleton.elim f 0
      simp [hf0]
    · obtain ⟨v, hv⟩ := exists_ne (0 : H)
      have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      let u₀ : H := ‖v‖⁻¹ • v
      have hu₀_mem : u₀ ∈ Metric.sphere (0 : H) 1 := by
        simp [u₀, norm_smul, inv_mul_cancel₀ hv_norm]
      have hs_comp : IsCompact (Metric.sphere (0 : H) 1) := isCompact_sphere (0 : H) 1
      have hcont : ContinuousOn (fun f : H => ‖J f‖) (Metric.sphere (0 : H) 1) :=
        (continuous_norm.comp J.continuous).continuousOn
      obtain ⟨f₀, hf₀_mem, hf₀_min⟩ := hs_comp.exists_isMinOn ⟨u₀, hu₀_mem⟩ hcont
      have hf₀_norm : ‖f₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hf₀_mem
      have hf₀_ne : f₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hf₀_norm]; exact one_ne_zero)
      have hJf₀_ne : J f₀ ≠ 0 := fun h0 => hf₀_ne (hJ_inj (h0.trans J.map_zero.symm))
      have hm_pos : 0 < ‖J f₀‖ := norm_pos_iff.mpr hJf₀_ne
      refine ⟨(‖J f₀‖)⁻¹, inv_pos.mpr hm_pos, fun f => ?_⟩
      by_cases hf0 : f = 0
      · simp [hf0]
      have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      let u : H := ‖f‖⁻¹ • f
      have hu_mem : u ∈ Metric.sphere (0 : H) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hf_pos.ne']
      have hmin : ‖J f₀‖ ≤ ‖J u‖ := hf₀_min hu_mem
      have hJu : ‖J u‖ = ‖f‖⁻¹ * ‖J f‖ := by
        simp only [u, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hf_pos.le)]
      rw [hJu] at hmin
      have hmul : ‖f‖ * ‖J f₀‖ ≤ ‖J f‖ := by
        calc
          ‖f‖ * ‖J f₀‖ ≤ ‖f‖ * (‖f‖⁻¹ * ‖J f‖) := by gcongr
          _ = ‖J f‖ := by field_simp
      calc
        ‖f‖ = (‖J f₀‖)⁻¹ * (‖f‖ * ‖J f₀‖) := by field_simp
        _ ≤ (‖J f₀‖)⁻¹ * ‖J f‖ := by gcongr

end OMA.P_mo_424934

theorem OMA.solution : type_of% @OMA.S_mo_424934.main :=
  OMA.P_mo_424934.solution_main
