import OMAStatements.S_mo_252077

open OMA.S_mo_252077

lemma entry_eq (z : ℝ) (hz : z ≠ 0) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : (!![1, 0; 0, z] : Matrix (Fin 2) (Fin 2) ℝ) * B * !![1, 0; 0, z] = !![1, 0; 0, z]) :
    B 1 1 * z = 1 := by
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at h11
  apply mul_left_cancel₀ hz
  nlinarith [h11]

theorem OMA.solution : type_of% @OMA.S_mo_252077.main := by
  refine ⟨fun z => !![1, 0; 0, z], ?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · intro z
    refine ⟨!![1, 0; 0, if z = 0 then 0 else z⁻¹], ?_⟩
    by_cases hz : z = 0
    · subst hz
      unfold IsMoorePenrose
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · unfold IsMoorePenrose
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hz]
  · intro B hB hc
    have key : ∀ z : ℝ, z ≠ 0 → B z 1 1 * z = 1 := fun z hz => entry_eq z hz (B z) (hB z).1
    have hcont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) := by fun_prop
    have hc2 : ContinuousAt (fun z => B z 1 1) 0 :=
      (hcont.continuousAt (x := B 0)).comp hc
    rw [Metric.continuousAt_iff] at hc2
    obtain ⟨δ, hδ, hδ'⟩ := hc2 1 one_pos
    set d := B 0 1 1 with hd
    set z : ℝ := min (δ / 2) (1 / (|d| + 2)) with hzdef
    have hzpos : 0 < z := lt_min (by linarith) (by positivity)
    have hz1 : z ≤ δ / 2 := min_le_left _ _
    have hz2 : z ≤ 1 / (|d| + 2) := min_le_right _ _
    have hzd : dist z 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hzpos]; linarith
    have h1 := hδ' hzd
    rw [Real.dist_eq] at h1
    have hk := key z hzpos.ne'
    have hb : B z 1 1 = z⁻¹ := by
      field_simp; linarith
    have hinv : |d| + 2 ≤ z⁻¹ := by
      rw [one_div] at hz2
      calc |d| + 2 = ((|d| + 2)⁻¹)⁻¹ := by rw [inv_inv]
        _ ≤ z⁻¹ := inv_anti₀ hzpos hz2
    rw [hb] at h1
    have := abs_sub_abs_le_abs_sub (z⁻¹) d
    have h3 : |z⁻¹| = z⁻¹ := abs_of_pos (inv_pos.mpr hzpos)
    rw [h3] at this
    linarith [abs_sub_comm (z⁻¹) d]
