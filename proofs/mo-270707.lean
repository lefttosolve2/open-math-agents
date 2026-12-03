import OMAStatements.S_mo_270707
namespace OMA.X_mo_270707

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem uniformMean (D : ℕ) (hD : 0 < D) :
    (∫ x : Fin D, (x.val : ℝ) ∂uniformOn Set.univ) = ((D : ℝ) - 1) / 2 := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hs : (∑ i : Fin D, (i.val : ℝ)) * 2 = (D : ℝ) * ((D : ℝ) - 1) := by
    have hh := Finset.sum_range_id_mul_two D
    have hh' := congrArg (fun i : ℕ => (i : ℝ)) hh
    push_cast [Nat.cast_sub (by omega : 1 ≤ D)] at hh'
    rw [Finset.sum_fin_eq_sum_range]
    convert hh' using 2
    exact Finset.sum_congr rfl (fun i hi => dif_pos (Finset.mem_range.mp hi))
  rw [uniformOn, ProbabilityTheory.cond, Measure.restrict_univ, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENat.toENNReal_coe, ENNReal.toReal_natCast, smul_eq_mul]
  field_simp
  linarith

private theorem concentration (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n D : ℕ) (hn : 0 < n) (hD : 0 < D)
    (X : Fin n → Ω → Fin D) (ε : ℝ) (hε : 0 ≤ ε)
    (hX : ∀ i, HasLaw (X i) (uniformOn Set.univ) P)
    (hind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P) :
    P {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ≤
      ENNReal.ofReal (16 * (ε + (D : ℝ)^2) / n) := by
  classical
  let Y : Fin n → Ω → ℝ := fun i ω => (X i ω).val
  let Z : Ω → ℝ := ∑ i, Y i
  have hcast : Measurable (fun x : Fin D => (x.val : ℝ)) := measurable_of_finite _
  have hm i : AEMeasurable (Y i) P := hcast.comp_aemeasurable (hX i).aemeasurable
  have hY i ω : 0 ≤ Y i ω ∧ Y i ω ≤ D := by
    change 0 ≤ ((X i ω).val : ℝ) ∧ ((X i ω).val : ℝ) ≤ D
    exact ⟨by positivity, by exact_mod_cast (X i ω).isLt.le⟩
  have hp i : MemLp (Y i) 2 P := MemLp.of_bound (hm i).aestronglyMeasurable D
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hY i ω).1]
      exact (hY i ω).2)
  have hZi : MemLp Z 2 P := by
    exact memLp_finsetSum' _ (fun i _ => hp i)
  have hmean : ∫ ω, Z ω ∂P = (n : ℝ) * ((D : ℝ) - 1) / 2 := by
    have hmeanY i : ∫ ω, Y i ω ∂P = ((D : ℝ) - 1) / 2 :=
      ((hX i).integral_comp hcast.aestronglyMeasurable).trans (uniformMean D hD)
    simp only [Z, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hp i).integrable (by norm_num))]
    simp [hmeanY, mul_div_assoc]
  have hvar : variance Z P ≤ (n : ℝ) * (D : ℝ)^2 := by
    have heq : variance Z P = ∑ i, variance (Y i) P :=
      IndepFun.variance_sum (fun i _ => hp i) (fun i _ j _ hij =>
        (hind i j hij).comp hcast hcast)
    rw [heq]
    calc
      ∑ i, variance (Y i) P ≤ ∑ _ : Fin n, (D : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := variance_le_sq_of_bounded
          (Filter.Eventually.of_forall (hY i)) (hm i)
        linarith [sq_nonneg (D : ℝ)]
      _ = _ := by simp
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases hlarge : (n : ℝ) / 4 ≤ ε
  · calc
      _ ≤ 1 := prob_le_one
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        apply (le_div_iff₀ hnr).mpr
        nlinarith [sq_nonneg (D : ℝ)]
  · have hsmall : ε < (n : ℝ) / 4 := lt_of_not_ge hlarge
    have hsub :
        {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ⊆
          {ω | (n : ℝ) / 4 ≤ |Z ω - ∫ x, Z x ∂P|} := by
      intro ω hω
      change |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε at hω
      change (n : ℝ) / 4 ≤ |Z ω - ∫ x, Z x ∂P|
      have hz : Z ω = ∑ i, ((X i ω).val : ℝ) := by simp [Z, Y, Finset.sum_apply]
      rw [hmean, hz]
      have hh := (abs_le.mp hω).1
      apply le_trans _ (le_abs_self _)
      linarith
    calc
      _ ≤ P {ω | (n : ℝ) / 4 ≤ |Z ω - ∫ x, Z x ∂P|} := measure_mono hsub
      _ ≤ ENNReal.ofReal (variance Z P / ((n : ℝ) / 4)^2) :=
        meas_ge_le_variance_div_sq hZi (by positivity)
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (n : ℝ) * (D : ℝ)^2 / ((n : ℝ) / 4)^2 :=
            div_le_div_of_nonneg_right hvar (sq_nonneg _)
          _ = 16 * (D : ℝ)^2 / n := by field_simp; ring
          _ ≤ _ := by gcongr; linarith

private theorem repeatedMarginals (n : ℕ) (hn : 0 < n) :
    let P : Measure (Fin 2) := uniformOn Set.univ
    ∃ X : Fin n → Fin 2 → Fin 2,
      (∀ i, HasLaw (X i) (uniformOn Set.univ) P) ∧
      P {ω | (∑ i, ((X i ω).val : ℝ)) = (n : ℝ) * 2 / 2} = 1/2 := by
  classical
  dsimp only
  refine ⟨fun _ ω => ω, fun _ => ⟨aemeasurable_id, Measure.map_id⟩, ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hset : {ω : Fin 2 | (∑ _i : Fin n, (ω.val : ℝ)) = (n : ℝ) * 2 / 2} = {1} := by
    ext ω
    fin_cases ω <;> simp [hn'.ne']
  rw [hset, uniformOn_univ]
  simp

end OMA.X_mo_270707

open OMA.X_mo_270707

theorem OMA.solution : type_of% @OMA.S_mo_270707.main := by
  exact ⟨concentration, repeatedMarginals⟩
