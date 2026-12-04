import OMAStatements.S_arxiv_2205_00730

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_00730.main := by
  intro P _ F hcont hconv hbdd
  let f : ℝ → ℝ := fun t => ⨆ p, F p t
  have hf_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) f := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy : a • x + b • y ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
    refine ciSup_le fun p => ?_
    have h1 := (hconv p).2 hx hy ha hb hab
    have h2 : F p x ≤ f x := le_ciSup (hbdd x hx) p
    have h3 : F p y ≤ f y := le_ciSup (hbdd y hy) p
    simp only [smul_eq_mul] at h1 ⊢
    nlinarith
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hlsc : ∃ δ₁ > 0, ∀ t ∈ Icc (0 : ℝ) 1, dist t t₀ < δ₁ → f t₀ - ε < f t := by
    have hlt : f t₀ - ε < f t₀ := by linarith
    obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup hlt
    have hε' : 0 < F p t₀ - (f t₀ - ε) := by linarith
    obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := (Metric.continuousWithinAt_iff.mp (hcont p t₀ ht₀)) _ hε'
    refine ⟨δ₁, hδ₁, fun t ht hdist => ?_⟩
    have hFp := hδ₁_prop ht hdist
    rw [Real.dist_eq, abs_lt] at hFp
    have hle : F p t ≤ f t := le_ciSup (hbdd t ht) p
    linarith
  have husc_right : ∃ δ₂ > 0, ∀ t ∈ Icc (0 : ℝ) 1, t₀ ≤ t → t - t₀ < δ₂ → f t < f t₀ + ε := by
    by_cases ht1 : t₀ = 1
    · refine ⟨1, zero_lt_one, fun t ht hle _ => ?_⟩
      have : t = t₀ := le_antisymm (ht1 ▸ ht.2) hle
      subst this; linarith
    · have h1_pos : 0 < 1 - t₀ := by have := ht₀.2; grind
      let M : ℝ := |f 1 - f t₀| + 1
      have hM : 0 < M := by positivity
      refine ⟨(1 - t₀) * (ε / M), by positivity, fun t ht hle hlt => ?_⟩
      let θ : ℝ := (t - t₀) / (1 - t₀)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hle) h1_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one h1_pos).mpr (by linarith [ht.2])
      have hcomb : (1 - θ) • t₀ + θ • (1 : ℝ) = t := by
        simp only [smul_eq_mul, θ]
        field_simp [h1_pos.ne']
        ring
      have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hcv := hf_conv.2 ht₀ h1mem (sub_nonneg.mpr hθ1) hθ0 (by ring)
      rw [hcomb] at hcv
      simp only [smul_eq_mul] at hcv
      have hθ_lt : θ < ε / M := (div_lt_iff₀ h1_pos).mpr (by linarith)
      have hstep : θ * (f 1 - f t₀) ≤ θ * M :=
        mul_le_mul_of_nonneg_left (by have := le_abs_self (f 1 - f t₀); linarith) hθ0
      have hprod : θ * M < ε := by
        have := mul_lt_mul_of_pos_right hθ_lt hM
        rwa [div_mul_cancel₀ _ hM.ne'] at this
      linarith
  have husc_left : ∃ δ₃ > 0, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ t₀ → t₀ - t < δ₃ → f t < f t₀ + ε := by
    by_cases ht0 : t₀ = 0
    · refine ⟨1, zero_lt_one, fun t ht hle _ => ?_⟩
      have : t = t₀ := le_antisymm hle (ht0 ▸ ht.1)
      subst this; linarith
    · have h0_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm ht0)
      let M : ℝ := |f 0 - f t₀| + 1
      have hM : 0 < M := by positivity
      refine ⟨t₀ * (ε / M), by positivity, fun t ht hle hlt => ?_⟩
      let θ : ℝ := (t₀ - t) / t₀
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hle) h0_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one h0_pos).mpr (by linarith [ht.1])
      have hcomb : (1 - θ) • t₀ + θ • (0 : ℝ) = t := by
        simp only [smul_eq_mul, θ]
        field_simp [h0_pos.ne']
        ring
      have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hcv := hf_conv.2 ht₀ h0mem (sub_nonneg.mpr hθ1) hθ0 (by ring)
      rw [hcomb] at hcv
      simp only [smul_eq_mul] at hcv
      have hθ_lt : θ < ε / M := (div_lt_iff₀ h0_pos).mpr (by linarith)
      have hstep : θ * (f 0 - f t₀) ≤ θ * M :=
        mul_le_mul_of_nonneg_left (by have := le_abs_self (f 0 - f t₀); linarith) hθ0
      have hprod : θ * M < ε := by
        have := mul_lt_mul_of_pos_right hθ_lt hM
        rwa [div_mul_cancel₀ _ hM.ne'] at this
      linarith
  obtain ⟨δ₁, hδ₁, h1⟩ := hlsc
  obtain ⟨δ₂, hδ₂, h2⟩ := husc_right
  obtain ⟨δ₃, hδ₃, h3⟩ := husc_left
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun t ht hdist => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hd1 : dist t t₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd2 : dist t t₀ < δ₂ := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : dist t t₀ < δ₃ := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
  rw [Real.dist_eq, abs_lt] at hd2 hd3
  have hlo : f t₀ - ε < f t := h1 t ht hd1
  have hhi : f t < f t₀ + ε := by
    rcases le_total t₀ t with hle | hle
    · exact h2 t ht hle hd2.2
    · exact h3 t ht hle (by linarith [hd3.1])
  constructor <;> linarith
