import OMAStatements.S_mo_401037

-- Problem: MathOverflow 401037 — Counterexample for uncentered maximal function under weak engulfing
-- Upstream: statements/mo-401037.lean (declaration OMA.S_mo_401037.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

open MeasureTheory ENNReal

namespace MO401037Proof

open OMA.S_mo_401037

noncomputable def B (x δ : ℝ) : Set ℝ :=
  if x = 0 then Set.Ioo (-δ) (min δ (δ ^ 2)) else Set.Ioo (x - δ) (x + δ)

lemma B_subset_sym (x δ : ℝ) : B x δ ⊆ Set.Ioo (x - δ) (x + δ) := by
  unfold B
  split_ifs with hx
  · subst hx
    intro t ht
    simp only [Set.mem_Ioo, zero_sub, zero_add] at ht ⊢
    exact ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  · exact Set.Subset.rfl

lemma starBall_subset (x δ : ℝ) (hδ : 0 < δ) :
    starBall B x δ ⊆ Set.Ioo (x - 3 * δ) (x + 3 * δ) := by
  intro t ht
  simp only [starBall, Set.mem_iUnion, Set.mem_setOf_eq] at ht
  obtain ⟨y, ⟨z, hzx, hzy⟩, hty⟩ := ht
  have hzx' := B_subset_sym x δ hzx
  have hzy' := B_subset_sym y δ hzy
  have hty' := B_subset_sym y δ hty
  simp only [Set.mem_Ioo] at hzx' hzy' hty' ⊢
  exact ⟨by linarith, by linarith⟩

lemma volume_B_ge_delta (x δ : ℝ) (hδ : 0 < δ) : ENNReal.ofReal δ ≤ volume (B x δ) := by
  unfold B
  split_ifs with hx
  · rw [Real.volume_Ioo]
    apply ENNReal.ofReal_le_ofReal
    have hmin : 0 < min δ (δ ^ 2) := lt_min hδ (sq_pos_of_pos hδ)
    linarith
  · rw [Real.volume_Ioo]
    apply ENNReal.ofReal_le_ofReal
    linarith

lemma lintegral_indicator_one (s t : Set ℝ) (hs : MeasurableSet s) :
    ∫⁻ u in t, ‖s.indicator (fun _ : ℝ => (1 : ℝ)) u‖ₑ = volume (s ∩ t) := by
  have hfn : (fun u : ℝ => ‖s.indicator (fun _ : ℝ => (1 : ℝ)) u‖ₑ) =
      s.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) := by
    funext u
    by_cases hu : u ∈ s <;> simp [hu]
  rw [hfn, lintegral_indicator hs, setLIntegral_one, Measure.restrict_apply hs, Set.inter_comm]

end MO401037Proof

theorem OMA.solution : type_of% @OMA.S_mo_401037.main := by
  refine ⟨MO401037Proof.B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Open and bounded
    intro x δ _
    unfold MO401037Proof.B
    split_ifs
    · exact ⟨isOpen_Ioo, Metric.isBounded_Ioo _ _⟩
    · exact ⟨isOpen_Ioo, Metric.isBounded_Ioo _ _⟩
  · -- 2. Monotone in δ
    intro x δ₁ δ₂ hδ₁ hlt
    unfold MO401037Proof.B
    split_ifs
    · intro t ht
      simp only [Set.mem_Ioo] at ht ⊢
      have hmin : min δ₁ (δ₁ ^ 2) ≤ min δ₂ (δ₂ ^ 2) :=
        min_le_min hlt.le (by nlinarith)
      exact ⟨by linarith, lt_of_lt_of_le ht.2 hmin⟩
    · intro t ht
      simp only [Set.mem_Ioo] at ht ⊢
      exact ⟨by linarith, by linarith⟩
  · -- 3. Union over δ > 0 is univ
    intro x
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · subst hx
      let δ : ℝ := max (|t| + 1) 2
      have hδ1 : 1 ≤ δ := le_trans (by norm_num) (le_max_right _ _)
      have hδ0 : 0 < δ := lt_of_lt_of_le zero_lt_one hδ1
      have hmin : min δ (δ ^ 2) = δ := min_eq_left (by nlinarith)
      refine ⟨δ, hδ0, ?_⟩
      simp only [MO401037Proof.B, ↓reduceIte, hmin, Set.mem_Ioo]
      have habs : |t| < δ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    · let δ : ℝ := |t - x| + 1
      refine ⟨δ, by positivity, ?_⟩
      simp only [MO401037Proof.B, hx, ↓reduceIte, Set.mem_Ioo]
      exact ⟨by linarith [neg_abs_le (t - x)], by linarith [le_abs_self (t - x)]⟩
  · -- 4. Intersection over δ > 0 is {x}
    intro x
    ext t
    simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_singleton_iff]
    constructor
    · intro hall
      by_contra hne
      have hpos : 0 < |t - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hmem := MO401037Proof.B_subset_sym x |t - x| (hall |t - x| hpos)
      simp only [Set.mem_Ioo] at hmem
      rcases le_or_gt x t with hle | hgt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hmem; linarith
      · rw [abs_of_neg (sub_neg.mpr hgt)] at hmem; linarith
    · rintro rfl δ hδ
      unfold MO401037Proof.B
      split_ifs with hx
      · subst hx
        simp only [Set.mem_Ioo, lt_min_iff]
        exact ⟨by linarith, hδ, sq_pos_of_pos hδ⟩
      · simp only [Set.mem_Ioo]
        exact ⟨by linarith, by linarith⟩
  · -- 5. Weak engulfing with c₃ = 6
    refine ⟨6, ENNReal.ofNat_ne_top, ?_⟩
    intro x δ hδ
    have h1 : volume (OMA.S_mo_401037.starBall MO401037Proof.B x δ) ≤
        volume (Set.Ioo (x - 3 * δ) (x + 3 * δ)) :=
      measure_mono (MO401037Proof.starBall_subset x δ hδ)
    have h2 : volume (Set.Ioo (x - 3 * δ) (x + 3 * δ)) = ENNReal.ofReal (6 * δ) := by
      rw [Real.volume_Ioo]
      congr 1; ring
    have h3 : ENNReal.ofReal (6 * δ) = (6 : ℝ≥0∞) * ENNReal.ofReal δ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
      simp
    have h4 : (6 : ℝ≥0∞) * ENNReal.ofReal δ ≤ (6 : ℝ≥0∞) * volume (MO401037Proof.B x δ) := by
      gcongr
      exact MO401037Proof.volume_B_ge_delta x δ hδ
    exact le_trans h1 (by rw [h2, h3]; exact h4)
  · -- 6. Counterexample for any finite C
    intro C hC
    set r : ℝ := C.toReal
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    have hC_eq : C = ENNReal.ofReal r := (ENNReal.ofReal_toReal hC).symm
    set ε : ℝ := min (1 / 2) (1 / (4 * (r + 1)) ^ 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_le : ε ≤ 1 / (4 * (r + 1)) ^ 2 := min_le_right _ _
    have hsqrt_le : Real.sqrt ε ≤ 1 / (4 * (r + 1)) := by
      have h1 := Real.sqrt_le_sqrt hε_le
      have hsq : Real.sqrt (1 / (4 * (r + 1)) ^ 2) = 1 / (4 * (r + 1)) := by
        rw [one_div, Real.sqrt_inv, Real.sqrt_sq (by linarith), ← one_div]
      rwa [hsq] at h1
    let f : ℝ → ℝ := (Set.Ioo (0 : ℝ) ε).indicator (fun _ => 1)
    have hf_loc : LocallyIntegrable f volume := by
      have hint : Integrable f volume :=
        (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
          measurableSet_Ioo
      exact hint.locallyIntegrable
    refine ⟨f, hf_loc, 0, ?_⟩
    -- Upper bound on M B f 0
    have hM_le : OMA.S_mo_401037.M MO401037Proof.B f 0 ≤ ENNReal.ofReal (Real.sqrt ε) := by
      unfold OMA.S_mo_401037.M
      refine iSup₂_le fun δ hδ => ?_
      unfold OMA.S_mo_401037.avg
      rw [MO401037Proof.lintegral_indicator_one _ _ measurableSet_Ioo]
      have hvol_ge : ENNReal.ofReal δ ≤ volume (MO401037Proof.B 0 δ) :=
        MO401037Proof.volume_B_ge_delta 0 δ hδ
      have hvol_ne0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
      have hvol_neTop : ENNReal.ofReal δ ≠ ⊤ := ENNReal.ofReal_ne_top
      have hdiv_le : volume (Set.Ioo 0 ε ∩ MO401037Proof.B 0 δ) / volume (MO401037Proof.B 0 δ) ≤
          volume (Set.Ioo 0 ε ∩ MO401037Proof.B 0 δ) / ENNReal.ofReal δ :=
        ENNReal.div_le_div_left hvol_ge _
      refine le_trans hdiv_le ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hvol_ne0) (Or.inl hvol_neTop),
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg ε)]
      by_cases hcmp : δ ≤ Real.sqrt ε
      · have hsub : Set.Ioo (0 : ℝ) ε ∩ MO401037Proof.B 0 δ ⊆ Set.Ioo (0 : ℝ) (δ ^ 2) := by
          intro t ht
          simp only [Set.mem_inter_iff, MO401037Proof.B, ↓reduceIte, Set.mem_Ioo] at ht ⊢
          exact ⟨ht.1.1, lt_of_lt_of_le ht.2.2 (min_le_right _ _)⟩
        refine le_trans (measure_mono hsub) ?_
        rw [Real.volume_Ioo, sub_zero]
        apply ENNReal.ofReal_le_ofReal
        nlinarith
      · push Not at hcmp
        have hsub : Set.Ioo (0 : ℝ) ε ∩ MO401037Proof.B 0 δ ⊆ Set.Ioo (0 : ℝ) ε := Set.inter_subset_left
        refine le_trans (measure_mono hsub) ?_
        rw [Real.volume_Ioo, sub_zero]
        apply ENNReal.ofReal_le_ofReal
        have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
        nlinarith [Real.sqrt_nonneg ε]
    -- Lower bound on Mt B f 0
    have hMt_ge : ENNReal.ofReal (2 / 3) ≤ OMA.S_mo_401037.Mt MO401037Proof.B f 0 := by
      unfold OMA.S_mo_401037.Mt
      let y : ℝ := ε / 2
      let δ : ℝ := 3 * ε / 4
      have hy0 : y ≠ 0 := by dsimp only [y]; linarith
      have hδ0 : 0 < δ := by dsimp only [δ]; linarith
      have h0in : (0 : ℝ) ∈ MO401037Proof.B y δ := by
        simp only [MO401037Proof.B, hy0, ↓reduceIte, Set.mem_Ioo, y, δ]
        exact ⟨by linarith, by linarith⟩
      refine le_trans ?_ (le_iSup₂_of_le y δ (le_iSup₂_of_le hδ0 h0in le_rfl))
      unfold OMA.S_mo_401037.avg
      rw [MO401037Proof.lintegral_indicator_one _ _ measurableSet_Ioo]
      have hsub : Set.Ioo (0 : ℝ) ε ⊆ MO401037Proof.B y δ := by
        intro t ht
        simp only [MO401037Proof.B, hy0, ↓reduceIte, Set.mem_Ioo, y, δ] at ht ⊢
        exact ⟨by linarith, by linarith⟩
      rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioo, sub_zero]
      have hvolB : volume (MO401037Proof.B y δ) = ENNReal.ofReal (3 * ε / 2) := by
        simp only [MO401037Proof.B, hy0, ↓reduceIte, Real.volume_Ioo, y, δ]
        congr 1; ring
      rw [hvolB, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by linarith)).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      apply ENNReal.ofReal_le_ofReal
      linarith
    -- Combine: C * M ≤ r / (4 * (r + 1)) < 2 / 3 ≤ Mt
    have hCM_le : C * OMA.S_mo_401037.M MO401037Proof.B f 0 ≤
        ENNReal.ofReal (r * (1 / (4 * (r + 1)))) := by
      rw [hC_eq, ENNReal.ofReal_mul hr_nn]
      gcongr
      exact le_trans hM_le (ENNReal.ofReal_le_ofReal hsqrt_le)
    have hstrict : ENNReal.ofReal (r * (1 / (4 * (r + 1)))) < ENNReal.ofReal (2 / 3) := by
      rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      have h1 : r * (1 / (4 * (r + 1))) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    exact lt_of_le_of_lt hCM_le (lt_of_lt_of_le hstrict hMt_ge)
