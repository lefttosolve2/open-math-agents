import OMAStatements.S_mo_187703
open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_187703
open scoped Topology ENNReal
private lemma half_gaussian : ((gaussianReal 0 1) (Iic 0)).toReal = 1/2 := by
  let μ := gaussianReal 0 1
  letI : NullSingletonClass μ := by
    dsimp [μ]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    infer_instance
  have hs : μ (Ici 0) = μ (Iic 0) := by
    have e := congrArg (fun m : Measure ℝ => m (Iic 0)) (gaussianReal_map_neg (μ := 0) (v := 1))
    simpa [Measure.map_apply measurable_neg measurableSet_Iic,
      show (fun x : ℝ => -x) ⁻¹' Iic 0 = Ici 0 by ext; simp, μ] using e
  have hc := probReal_compl_eq_one_sub (μ := μ) (measurableSet_Iic (a := (0:ℝ)))
  rw [compl_Iic, measureReal_def, measure_congr Ioi_ae_eq_Ici, hs, measureReal_def] at hc
  change (μ (Iic 0)).toReal = _
  linarith
private lemma gap (k : ℕ) (x : Fin (2*k+1) → ℝ) :
    empirical (2*k+1) (1/2) 0 (gaussianReal 0 1) x ∉ Ioo (-(1/2):ℝ) (1/2) := by
  classical
  let m := (Finset.univ.filter (fun i : Fin (2*k+1) => x i ≤ 0)).card
  have hs : (∑ i : Fin (2*k+1), if x i ≤ 0 then (1:ℝ) else 0) = m := by
    simp [m]
  have he : empirical (2*k+1) (1/2) 0 (gaussianReal 0 1) x = (m:ℝ)-k-1/2 := by
    unfold empirical
    rw [show (2:ℝ)*(1/2)=1 by norm_num, Real.rpow_one]
    simp only [zero_mul, half_gaussian, hs, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp
    <;> ring
  rw [he]
  intro ⟨h1,h2⟩
  rcases le_or_gt m k with h|h
  · have : (m:ℝ) ≤ k := by exact_mod_cast h
    linarith
  · have : (k:ℝ)+1 ≤ m := by exact_mod_cast h
    linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187703.main) := by
  intro h
  have smooth : SmoothLaw (gaussianReal 0 1) := by
    refine ⟨gaussianPDFReal 0 1, ?_, gaussianPDFReal_nonneg 0 1, ?_⟩
    · unfold gaussianPDFReal
      fun_prop
    · exact gaussianReal_of_var_ne_zero 0 one_ne_zero
  have ht := h (gaussianReal 0 1) smooth (1/2) (by norm_num) 0 le_rfl
  have hsub : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ => k) (fun k => by omega) tendsto_id
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (ht.comp hsub)
    (isOpen_Ioo : IsOpen (Ioo (-(1/2):ℝ) (1/2)))
  have hz (k : ℕ) :
      ((empiricalLaw (gaussianReal 0 1) (2*k+1) (1/2) 0 : ProbabilityMeasure ℝ) : Measure ℝ)
        (Ioo (-(1/2):ℝ) (1/2)) = 0 := by
    change (Measure.map (empirical (2*k+1) (1/2) 0 (gaussianReal 0 1)) _) _ = 0
    by_cases hm : AEMeasurable (empirical (2*k+1) (1/2) 0 (gaussianReal 0 1))
      (Measure.pi (fun _ : Fin (2*k+1) => gaussianReal 0 1))
    · rw [Measure.map_apply_of_aemeasurable hm measurableSet_Ioo]
      have he : (empirical (2*k+1) (1/2) 0 (gaussianReal 0 1)) ⁻¹' Ioo (-(1/2):ℝ) (1/2) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact gap k
      rw [he, measure_empty]
    · rw [Measure.map_of_not_aemeasurable hm]
      rfl
  simp only [Function.comp_def] at hlim
  simp only [hz, liminf_const] at hlim
  have hb : (brownianMarginal 0 : Measure ℝ) (Ioo (-(1/2):ℝ) (1/2)) = 1 := by
    change (gaussianReal 0 (Real.toNNReal 0)) _ = 1
    simp [gaussianReal_zero_var]
  rw [hb] at hlim
  exact (not_le_of_gt (zero_lt_one : (0:ℝ≥0∞) < 1)) hlim
