import OMAStatements.S_mo_430088

/-!
# Proof of Convex Order of Two Pushforwards (mo-430088)

We prove that if `F` is a.e. a convex combination of measure-preserving
rearrangements of `G`, then `F` is integrable and `ρ.map F` is dominated by
`ρ.map G` in convex order.
-/

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_430088.main := by
  intro d n ρ F G τ w hρ _hρ_ac hF_meas hG_meas hG_int hτ hw_nn hw_sum hF_eq
  have hGτ_int : ∀ i, Integrable (fun x => G (τ i x)) ρ := fun i =>
    (integrable_map_measure hG_meas.aestronglyMeasurable (hτ i).measurable.aemeasurable).mp
      (by simpa [(hτ i).map_eq] using hG_int)
  have hsum_int : Integrable (fun x => ∑ i, w i • G (τ i x)) ρ :=
    integrable_finsetSum _ fun i _ => (hGτ_int i).smul (w i)
  have hF_int : Integrable F ρ := hsum_int.congr (hF_eq.mono fun _ hx => hx.symm)
  refine ⟨hF_int, ?_⟩
  intro h hh hh_int
  have hh_cont : Continuous h := by
    have hcontOn := hh.continuousOn_interior
    rw [interior_univ] at hcontOn
    exact continuousOn_univ.mp hcontOn
  let U : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | h p.1 < p.2}
  have hU_open : IsOpen U := isOpen_lt (hh_cont.comp continuous_fst) continuous_snd
  have hU_conv : Convex ℝ U := by
    intro p hp q hq a b ha hb hab
    change h (a • p.1 + b • q.1) < a * p.2 + b * q.2
    have hp' : h p.1 < p.2 := hp
    have hq' : h q.1 < q.2 := hq
    calc h (a • p.1 + b • q.1)
        ≤ a * h p.1 + b * h q.1 := hh.2 (mem_univ _) (mem_univ _) ha hb hab
      _ < a * p.2 + b * q.2 := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp only [zero_add] at hab
          subst hab
          simpa using hq'
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp' ha')
            (mul_le_mul_of_nonneg_left hq'.le hb)
  have hp0 : ((0 : EuclideanSpace ℝ (Fin d)), h 0 - 1) ∉ U := by
    change ¬ (h 0 < h 0 - 1)
    linarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hU_conv hU_open hp0
  set α : ℝ := f (0, 1)
  have hf_snd : ∀ t : ℝ, f ((0 : EuclideanSpace ℝ (Fin d)), t) = t * α := by
    intro t
    have hpair : ((0 : EuclideanSpace ℝ (Fin d)), t) =
        t • ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) := by
      ext <;> simp
    rw [hpair, map_smul, smul_eq_mul]
  have hα_pos : 0 < α := by
    have h1 : ((0 : EuclideanSpace ℝ (Fin d)), h 0 + 1) ∈ U := by
      change h 0 < h 0 + 1
      linarith
    have h2 := hf _ h1
    rw [hf_snd, hf_snd] at h2
    linarith
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    f.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)
  have h_lower : ∀ y : EuclideanSpace ℝ (Fin d),
      -(α⁻¹ * L y) + α⁻¹ * f (0, h 0 - 1) ≤ h y := by
    intro y
    have h_mul : f (0, h 0 - 1) ≤ L y + h y * α := by
      by_contra hlt
      push Not at hlt
      set ε : ℝ := (f (0, h 0 - 1) - (L y + h y * α)) / (2 * α)
      have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
      have hmem : (y, h y + ε) ∈ U := by
        change h y < h y + ε
        linarith
      have hsep : f (0, h 0 - 1) < L y + (h y + ε) * α := by
        have h1 := hf _ hmem
        have hdecomp : (y, h y + ε) =
            (y, (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin d)), h y + ε) := by
          ext <;> simp
        rw [hdecomp, map_add, hf_snd (h y + ε)] at h1
        exact h1
      have hεα : ε * α = (f (0, h 0 - 1) - (L y + h y * α)) / 2 := by
        dsimp [ε]
        field_simp
      linarith
    have h_div := mul_le_mul_of_nonneg_left h_mul (inv_nonneg.mpr hα_pos.le)
    have hα_ne : α ≠ 0 := hα_pos.ne'
    have : α⁻¹ * (L y + h y * α) = α⁻¹ * L y + h y := by
      field_simp
    linarith
  let g_low : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => -(α⁻¹ * L (F x)) + α⁻¹ * f (0, h 0 - 1)
  have hg_low_int : Integrable g_low ρ := by
    have hLF : Integrable (fun x => L (F x)) ρ := L.integrable_comp hF_int
    exact ((hLF.const_mul α⁻¹).neg).add (integrable_const _)
  have hhG_int : Integrable (h ∘ G) ρ :=
    (integrable_map_measure hh_cont.measurable.aestronglyMeasurable hG_meas.aemeasurable).mp hh_int
  have hhGτ_int : ∀ i, Integrable (fun x => h (G (τ i x))) ρ := fun i =>
    (integrable_map_measure (hh_cont.measurable.comp hG_meas).aestronglyMeasurable
      (hτ i).measurable.aemeasurable).mp (by rw [(hτ i).map_eq]; exact hhG_int)
  let U_bound : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ∑ i, w i * h (G (τ i x))
  have hU_int : Integrable U_bound ρ :=
    integrable_finsetSum _ fun i _ => (hhGτ_int i).const_mul (w i)
  have h_le_ae : ∀ᵐ x ∂ρ, h (F x) ≤ U_bound x := by
    filter_upwards [hF_eq] with x hx
    change h (F x) ≤ ∑ i, w i * h (G (τ i x))
    rw [hx]
    simpa [smul_eq_mul] using
      hh.map_sum_le (fun i _ => hw_nn i) hw_sum (fun i _ => mem_univ _)
  have hhF_int : Integrable (fun x => h (F x)) ρ :=
    (hg_low_int.norm.add hU_int.norm).mono'
      (hh_cont.measurable.comp hF_meas).aestronglyMeasurable
      (by
        filter_upwards [h_le_ae] with x hx
        have hlow : g_low x ≤ h (F x) := h_lower (F x)
        change ‖h (F x)‖ ≤ ‖g_low x‖ + ‖U_bound x‖
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [neg_abs_le (g_low x), abs_nonneg (U_bound x)],
          by linarith [le_abs_self (U_bound x), abs_nonneg (g_low x)]⟩)
  have hhF_map_int : Integrable h (ρ.map F) :=
    (integrable_map_measure hh_cont.measurable.aestronglyMeasurable
      hF_meas.aemeasurable).mpr hhF_int
  refine ⟨hhF_map_int, ?_⟩
  have h_int_eq : ∀ i, ∫ x, h (G (τ i x)) ∂ρ = ∫ x, h (G x) ∂ρ := fun i => by
    change ∫ x, (h ∘ G) (τ i x) ∂ρ = ∫ x, (h ∘ G) x ∂ρ
    rw [← integral_map (hτ i).measurable.aemeasurable
      (hh_cont.measurable.comp hG_meas).aestronglyMeasurable, (hτ i).map_eq]
  calc ∫ y, h y ∂ρ.map F
      = ∫ x, h (F x) ∂ρ :=
        integral_map hF_meas.aemeasurable hh_cont.measurable.aestronglyMeasurable
    _ ≤ ∫ x, U_bound x ∂ρ := integral_mono_ae hhF_int hU_int h_le_ae
    _ = ∑ i, ∫ x, w i * h (G (τ i x)) ∂ρ :=
        integral_finsetSum _ fun i _ => (hhGτ_int i).const_mul (w i)
    _ = ∑ i, w i * ∫ x, h (G (τ i x)) ∂ρ := by simp_rw [integral_const_mul]
    _ = ∑ i, w i * ∫ x, h (G x) ∂ρ := by simp_rw [h_int_eq]
    _ = (∑ i, w i) * ∫ x, h (G x) ∂ρ := by rw [← Finset.sum_mul]
    _ = ∫ x, h (G x) ∂ρ := by rw [hw_sum, one_mul]
    _ = ∫ y, h y ∂ρ.map G :=
        (integral_map hG_meas.aemeasurable hh_cont.measurable.aestronglyMeasurable).symm
