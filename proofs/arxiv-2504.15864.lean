import OMAStatements.S_arxiv_2504_15864

open scoped NNReal ENNReal ENat BigOperators
open MeasureTheory Set Filter

namespace OMA.S_arxiv_2504_15864

/-! An affine minorant gives a lower bound on the loaded envelope.
Two full-rank test strains then give incompatible bounds on the shift. -/

private theorem box_mass : squareVolume Set.univ = 1 := by
  change volume.restrict square Set.univ = 1
  rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, square, Measure.prod_prod]
  norm_num [Real.volume_Icc]

private theorem mean_gradient (u : Variation) (i : Fin 3) (j : Fin 2) :
    ∫ x, u.gradient x i j ∂squareVolume = 0 := by
  let bump : ContDiffBump (0 : Plane) := ⟨2, 3, by norm_num, by norm_num⟩
  have inside (x : Plane) (hx : x ∈ square) : x ∈ Metric.ball (0 : Plane) bump.rIn := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    change max ‖x.1‖ ‖x.2‖ < (2 : ℝ)
    rcases hx with ⟨ha, hb⟩
    rw [Real.norm_of_nonneg ha.1, Real.norm_of_nonneg hb.1]
    exact max_lt (by linarith [ha.2]) (by linarith [hb.2])
  change (∫ x in square, u.gradient x i j) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [u.gradient_zero x hx]; rfl)]
  have h := u.weak_gradient bump bump.contDiff bump.hasCompactSupport i j
  have h₁ : (fun x => bump x * u.gradient x i j) = (fun x => u.gradient x i j) := by
    funext x
    by_cases hx : x ∈ square
    · rw [bump.one_of_mem_closedBall (Metric.ball_subset_closedBall (inside x hx)), one_mul]
    · rw [u.gradient_zero x hx]; simp
  have h₂ : (fun x => u.displacement x i * fderiv ℝ (⇑bump) x (direction j)) = 0 := by
    funext x
    by_cases hx : x ∈ square
    · have hd : fderiv ℝ (⇑bump) x = 0 :=
        ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
          (bump.eventuallyEq_one_of_mem_ball (inside x hx))).fderiv
      simp [hd]
    · rw [u.displacement_zero x hx]; simp
  rw [h₁, h₂] at h
  simpa using h

private theorem extendedIntegral_coe {f : Plane → ℝ} (hf : Integrable f squareVolume) :
    extendedIntegral (fun x => (f x : EReal)) = ((∫ x, f x ∂squareVolume : ℝ) : EReal) := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub]
  unfold extendedIntegral
  simp only [EReal.real_coe_toENNReal, ← EReal.coe_neg]
  have hneg : (∫⁻ x, ENNReal.ofReal (-f x) ∂squareVolume) ≠ ⊤ :=
    ne_of_lt hf.neg.lintegral_lt_top
  rw [← EReal.coe_ennreal_toReal (ne_of_lt hf.lintegral_lt_top),
    ← EReal.coe_ennreal_toReal hneg]

private theorem affine_quasiconvex (a b : ℝ) : MorreyQuasiconvex (fun ξ =>
    ((a * (ξ 0 0 + ξ 1 1) + b : ℝ) : EReal)) := by
  have hcont : Continuous (fun ξ : Strain => a * (ξ 0 0 + ξ 1 1) + b) := by fun_prop
  let : MeasurableSpace Strain := borel Strain
  let : BorelSpace Strain := ⟨rfl⟩
  refine ⟨(continuous_coe_real_ereal.comp hcont).measurable, ?_⟩
  intro ξ u
  let : IsFiniteMeasure squareVolume := ⟨by rw [box_mass]; exact ENNReal.one_lt_top⟩
  have hg (i : Fin 3) (j : Fin 2) : Integrable (fun x => u.gradient x i j) squareVolume :=
    (u.integrable_gradient i j).mono_measure Measure.restrict_le_self
  let v : ℝ := a * (ξ 0 0 + ξ 1 1) + b
  let d : Plane → ℝ := fun x => a * (u.gradient x 0 0 + u.gradient x 1 1)
  have hi : Integrable d squareVolume := ((hg 0 0).add (hg 1 1)).const_mul a
  have hm : (∫ x, d x ∂squareVolume) = 0 := by
    unfold d
    rw [integral_const_mul, integral_add (hg 0 0) (hg 1 1), mean_gradient, mean_gradient]
    simp
  have hv : Integrable (fun _ : Plane => v) squareVolume := integrable_const v
  have hsum : Integrable (fun x => v + d x) squareVolume := hv.add hi
  have havg : (∫ x, (v + d x) ∂squareVolume) = v := by
    rw [integral_add hv hi, hm, add_zero, integral_const]
    simp [measureReal_def, box_mass]
  have hfun : (fun x => ((a * ((ξ + u.gradient x) 0 0 + (ξ + u.gradient x) 1 1) + b : ℝ) : EReal)) =
      (fun x => ((v + d x : ℝ) : EReal)) := by
    funext x
    apply congrArg (fun y : ℝ => (y : EReal))
    simp only [Matrix.add_apply, v, d]
    ring
  change (v : EReal) ≤ extendedIntegral _
  rw [hfun, extendedIntegral_coe hsum, havg]

private theorem envelope_le (f : Strain → EReal) (ξ : Strain) :
    quasiconvexEnvelope f ξ ≤ f ξ := by
  apply sSup_le
  rintro _ ⟨g, ⟨_, hg⟩, rfl⟩
  exact hg ξ

private theorem le_envelope {f g : Strain → EReal} (hg : MorreyQuasiconvex g) (hgf : g ≤ f)
    (ξ : Strain) : g ξ ≤ quasiconvexEnvelope f ξ :=
  le_sSup ⟨g, ⟨hg, hgf⟩, rfl⟩

noncomputable def columnSquare (F : BulkMatrix) (j : Fin 3) : ℝ := ∑ i, F i j ^ 2

noncomputable def columnEnergy (F : BulkMatrix) : ℝ := ∑ j, columnSquare F j ^ 2

private theorem columnEnergy_nonneg (F : BulkMatrix) : 0 ≤ columnEnergy F := by
  unfold columnEnergy
  positivity

noncomputable def energy (F : BulkMatrix) : EReal :=
  (max (ENNReal.ofReal (columnEnergy F) + (4 : ENNReal) * (ENNReal.ofReal F.det)⁻¹)
    (7 : ENNReal) : ENNReal)

private theorem energy_positive_det {F : BulkMatrix} (hF : 0 < F.det) :
    energy F = ((max (columnEnergy F + 4 / F.det) 7 : ℝ) : EReal) := by
  have h1 : 0 ≤ 4 / F.det := by positivity
  have h2 : 0 ≤ columnEnergy F := columnEnergy_nonneg F
  unfold energy
  rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hF]
  rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num,
    show (7 : ENNReal) = ENNReal.ofReal 7 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_add h2 (by positivity : 0 ≤ 4 * F.det⁻¹),
    ← Monotone.map_max ENNReal.ofReal_mono, EReal.coe_ennreal_ofReal, max_eq_left]
  exact le_trans (by norm_num : (0 : ℝ) ≤ 7) (le_max_right _ _)

private theorem energy_nonpositive_det {F : BulkMatrix} (hF : F.det ≤ 0) : energy F = ⊤ := by
  simp [energy, ENNReal.ofReal_eq_zero.2 hF, ENNReal.mul_top]

private theorem energy_admissible : Admissible energy 1 := by
  have hcont : Continuous columnEnergy := by unfold columnEnergy columnSquare; fun_prop
  have hvol : Continuous (fun F : BulkMatrix => (ENNReal.ofReal F.det)⁻¹) :=
    (ENNReal.continuous_ofReal.comp continuous_id.matrix_det).inv
  have hc : Continuous energy := continuous_coe_ennreal_ereal.comp
    (((ENNReal.continuous_ofReal.comp hcont).add
      ((ENNReal.continuous_const_mul (by norm_num : (4 : ENNReal) ≠ ⊤)).comp hvol)).max continuous_const)
  refine ⟨hc, ?_, 4, 1/3, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro F
    constructor
    · intro h
      by_contra! hp
      rw [energy_positive_det hp] at h
      exact EReal.coe_ne_top _ h
    · exact energy_nonpositive_det
  · intro F
    by_cases hF : 0 < F.det
    · rw [energy_positive_det hF, EReal.coe_le_coe_iff]
      have hsum : 0 ≤ ∑ j : Fin 3, columnSquare F j := by unfold columnSquare; positivity
      have hnorm : frobenius F ^ (4 : ℝ) = (∑ j : Fin 3, columnSquare F j)^2 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        change (Real.sqrt (∑ j : Fin 3, columnSquare F j)) ^ 4 = _
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hsum]
      rw [hnorm]
      apply le_trans _ (le_max_left _ _)
      have h₁ := sq_nonneg (columnSquare F 0 - columnSquare F 1)
      have h₂ := sq_nonneg (columnSquare F 0 - columnSquare F 2)
      have h₃ := sq_nonneg (columnSquare F 1 - columnSquare F 2)
      have hD : 0 ≤ 4 / F.det := by positivity
      simp only [columnEnergy, Fin.sum_univ_three]
      nlinarith
    · rw [energy_nonpositive_det (le_of_not_gt hF)]; exact le_top
  · intro δ hδ
    refine ⟨8 + 4 / δ, by positivity, ?_⟩
    intro F hF
    rw [energy_positive_det (hδ.trans_le hF), EReal.coe_le_coe_iff]
    have hsum : 0 ≤ ∑ j : Fin 3, columnSquare F j := by unfold columnSquare; positivity
    have hnorm : frobenius F ^ (4 : ℝ) = (∑ j : Fin 3, columnSquare F j)^2 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      change (Real.sqrt (∑ j : Fin 3, columnSquare F j)) ^ 4 = _
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hsum]
    rw [hnorm]
    have hm : 4 / F.det ≤ 4 / δ := div_le_div_of_nonneg_left (by norm_num) hδ hF
    have ha : 0 ≤ columnSquare F 0 := by unfold columnSquare; positivity
    have hb : 0 ≤ columnSquare F 1 := by unfold columnSquare; positivity
    have hc' : 0 ≤ columnSquare F 2 := by unfold columnSquare; positivity
    have hd : 0 ≤ 4 / δ := by positivity
    have he : 0 ≤ (4 / δ) * (∑ j : Fin 3, columnSquare F j)^2 := by positivity
    apply max_le
    · simp only [columnEnergy, Fin.sum_univ_three] at *
      nlinarith [mul_nonneg ha hb, mul_nonneg ha hc', mul_nonneg hb hc']
    · nlinarith [sq_nonneg (∑ j : Fin 3, columnSquare F j)]

private theorem energy_ge_seven (F : BulkMatrix) : ((7 : ℝ) : EReal) ≤ energy F := by
  by_cases h : 0 < F.det
  · rw [energy_positive_det h, EReal.coe_le_coe_iff]
    exact le_max_right _ _
  · rw [energy_nonpositive_det (le_of_not_gt h)]; exact le_top

private theorem quartic_support (x : ℝ) : 32 * x - 48 ≤ x ^ 4 := by
  have h := mul_nonneg (sq_nonneg (x - 2)) (by positivity : 0 ≤ (x + 2) ^ 2 + 8)
  nlinarith

private theorem column_entry (F : BulkMatrix) (i j : Fin 3) : F i j ^ 2 ≤ columnSquare F j := by
  exact Finset.single_le_sum (fun k _ => sq_nonneg (F k j)) (Finset.mem_univ i)

private theorem column_support (F : BulkMatrix) :
    32 * (F 0 0 + F 1 1) - 96 ≤ columnEnergy F := by
  have h₀ := mul_self_le_mul_self (sq_nonneg (F 0 0)) (column_entry F 0 0)
  have h₁ := mul_self_le_mul_self (sq_nonneg (F 1 1)) (column_entry F 1 1)
  simp only [columnEnergy, Fin.sum_univ_three]
  nlinarith [quartic_support (F 0 0), quartic_support (F 1 1), sq_nonneg (columnSquare F 2)]

private theorem loaded_minorant (ξ : Strain) (a : Fin 3 → ℝ) :
    ((32 * (ξ 0 0 + ξ 1 1) - 92 : ℝ) : EReal) ≤ loaded energy 1 (appendColumn ξ a) := by
  let F := appendColumn ξ a
  by_cases hF : 0 < F.det
  · change ((32 * (ξ 0 0 + ξ 1 1) - 92 : ℝ) : EReal) ≤ energy F + ↑((1 : ℝ) * F.det)
    rw [energy_positive_det hF, ← EReal.coe_add, EReal.coe_le_coe_iff, one_mul]
    have hsupport := column_support F
    have hdiag0 : F 0 0 = ξ 0 0 := rfl
    have hdiag1 : F 1 1 = ξ 1 1 := rfl
    rw [hdiag0, hdiag1] at hsupport
    have hpressure : 4 ≤ 4 / F.det + F.det := by
      have h := (le_div_iff₀ hF).2 (show (4 - F.det) * F.det ≤ 4 by nlinarith [sq_nonneg (F.det - 2)])
      linarith
    have hmax := le_max_left (columnEnergy F + 4 / F.det) 7
    linarith
  · unfold loaded
    rw [energy_nonpositive_det (le_of_not_gt hF), EReal.top_add_coe]
    exact le_top

private def smallStrain : Strain := !![1, 0; 0, 1; 0, 0]
private def largeStrain : Strain := !![2, 0; 0, 2; 0, 0]
private def thirdColumn : Fin 3 → ℝ := ![0, 0, 1]

private theorem small_completion : appendColumn smallStrain thirdColumn =
    (Matrix.diagonal ![1, 1, 1] : BulkMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem large_completion : appendColumn largeStrain thirdColumn =
    (Matrix.diagonal ![2, 2, 1] : BulkMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem small_det : (appendColumn smallStrain thirdColumn).det = 1 := by
  rw [small_completion, Matrix.det_diagonal, Fin.prod_univ_three]
  change (1 : ℝ) * 1 * 1 = 1
  norm_num

private theorem large_det : (appendColumn largeStrain thirdColumn).det = 4 := by
  rw [large_completion, Matrix.det_diagonal, Fin.prod_univ_three]
  change (2 : ℝ) * 2 * 1 = 4
  norm_num

private theorem small_energy : energy (appendColumn smallStrain thirdColumn) = ((7 : ℝ) : EReal) := by
  rw [energy_positive_det (small_det ▸ zero_lt_one), small_det, small_completion]
  rw [show columnEnergy (Matrix.diagonal ![1, 1, 1]) = 3 by
    simp only [columnEnergy, columnSquare, Fin.sum_univ_three]
    change ((1 : ℝ)^2 + 0^2 + 0^2)^2 + (0^2 + 1^2 + 0^2)^2 + (0^2 + 0^2 + 1^2)^2 = 3
    norm_num]
  norm_num

private theorem large_energy : energy (appendColumn largeStrain thirdColumn) = ((34 : ℝ) : EReal) := by
  rw [energy_positive_det (large_det ▸ (by norm_num : (0 : ℝ) < 4)), large_det, large_completion]
  rw [show columnEnergy (Matrix.diagonal ![2, 2, 1]) = 33 by
    simp only [columnEnergy, columnSquare, Fin.sum_univ_three]
    change ((2 : ℝ)^2 + 0^2 + 0^2)^2 + (0^2 + 2^2 + 0^2)^2 + (0^2 + 0^2 + 1^2)^2 = 33
    norm_num]
  norm_num

private theorem small_loaded_energy : loaded energy 1 (appendColumn smallStrain thirdColumn) =
    ((8 : ℝ) : EReal) := by
  unfold loaded
  rw [small_energy, small_det, ← EReal.coe_add]
  norm_num

private theorem disprove_pressure_independence : ¬ PressureIndependence := by
  intro h
  obtain ⟨c, hc⟩ := h energy 1 energy_admissible
  have upper {W : BulkMatrix → EReal} (ξ : Strain) (a : Fin 3 → ℝ) :
      quasiconvexEnvelope (reduced W) ξ ≤ W (appendColumn ξ a) :=
    (envelope_le _ ξ).trans (iInf_le _ a)
  have hsmall : quasiconvexEnvelope (reduced energy) smallStrain = ((7 : ℝ) : EReal) := by
    apply le_antisymm ((upper smallStrain thirdColumn).trans_eq small_energy)
    have h := le_envelope (affine_quasiconvex 0 7)
      (f := reduced energy) (fun ξ => by
        change ((0 * (ξ 0 0 + ξ 1 1) + 7 : ℝ) : EReal) ≤ reduced energy ξ
        rw [zero_mul, zero_add]
        exact le_iInf fun a => energy_ge_seven (appendColumn ξ a)) smallStrain
    simpa using h
  have hle : c ≤ 1 := by
    have h₁ := (upper (W := loaded energy 1) smallStrain thirdColumn).trans_eq small_loaded_energy
    rw [hc, hsmall, ← EReal.coe_add, EReal.coe_le_coe_iff] at h₁
    linarith
  have hlarge : ((36 : ℝ) : EReal) ≤ quasiconvexEnvelope (reduced (loaded energy 1)) largeStrain := by
    have h₁ := le_envelope (affine_quasiconvex 32 (-92))
      (f := reduced (loaded energy 1)) (fun ξ => by
        apply le_iInf
        intro a
        simpa only [sub_eq_add_neg] using loaded_minorant ξ a) largeStrain
    norm_num [largeStrain] at h₁
    exact h₁
  have hlarge' := (upper (W := energy) largeStrain thirdColumn).trans_eq large_energy
  rw [hc] at hlarge
  have h₂ := hlarge.trans (by simpa only [add_comm] using add_le_add_right hlarge' (c : EReal))
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h₂
  linarith

end OMA.S_arxiv_2504_15864

open OMA.S_arxiv_2504_15864 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_15864.main) := by
  exact disprove_pressure_independence
