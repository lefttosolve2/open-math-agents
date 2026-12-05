import OMAStatements.S_mo_489685

open MeasureTheory Set OMA.S_mo_489685
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_489685.main := by
  rintro ⟨K, hK, hid⟩
  let D : Set ℝ := Icc (1/4) (3/4)
  have hD : D ⊆ domain := fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcpt : IsCompact (D ×ˢ D) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcpt.bddAbove_image (hK.mono (Set.prod_mono hD hD)).norm
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound (x y : ℝ) (hx : x ∈ D) (hy : y ∈ D) : ‖K (x, y)‖ ≤ C :=
    (hB (Set.mem_image_of_mem _ ⟨hx, hy⟩)).trans (le_max_left _ _)
  let δ := 1 / (4 * (C+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1/4 := by
    dsimp [δ]
    rw [div_le_iff₀ (by positivity)]
    linarith
  let J : Set ℝ := Icc (1/2) (1/2+δ)
  have hJD : J ⊆ D := fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hJdom := hJD.trans hD
  have hv : volume J = ENNReal.ofReal δ := by
    simp [J, Real.volume_Icc]
  have hJfin : volume J < ∞ := by rw [hv]; exact ENNReal.ofReal_lt_top
  let f : ℝ → ℝ := J.indicator (fun _ => 1)
  have hf : MemLp f 2 (volume.restrict domain) :=
    memLp_indicator_const _ measurableSet_Icc 1
      (Or.inr ((Measure.restrict_le_self J).trans_lt hJfin).ne)
  have heq := ae_restrict_of_ae_restrict_of_subset hJdom (hid f hf)
  have : (ae (volume.restrict J)).NeBot := by
    apply ae_neBot.mpr
    intro h
    have hz := congrArg (fun μ : Measure ℝ => μ univ) h
    simp [Measure.restrict_apply, hv, ENNReal.ofReal_eq_zero, hδ.not_ge] at hz
  obtain ⟨x, hxJ, hx⟩ := ((ae_restrict_mem measurableSet_Icc).and heq).exists
  change x ∈ J at hxJ
  have hIx : (∫ y in J, K (x, y)) = 1 := by
    change (∫ y in domain, K (x, y) * f y) = f x at hx
    rw [show f x = 1 by simp [f, hxJ]] at hx
    have hpoint (y : ℝ) : K (x, y) * f y = J.indicator (fun z => K (x, z)) y := by
      by_cases hy : y ∈ J <;> simp [f, hy]
    simp_rw [hpoint] at hx
    rwa [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr hJdom] at hx
  have hb := norm_setIntegral_le_of_norm_le_const_ae hJfin
    ((ae_restrict_mem measurableSet_Icc).mono (fun y hy => hbound x y (hJD hxJ) (hJD hy)))
  rw [hIx, norm_one, Measure.real, hv, ENNReal.toReal_ofReal hδ.le] at hb
  have hmul : C * δ < 1 := by
    dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  exact (not_lt_of_ge hb) hmul
