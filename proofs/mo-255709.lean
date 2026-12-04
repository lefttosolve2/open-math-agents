import OMAStatements.S_mo_255709

open OMA.S_mo_255709

theorem OMA.solution : type_of% @OMA.S_mo_255709.main := by
  intro ι U H _ _ _ _ _ e Q q σ D hQ hq hs
  dsimp only
  let b : ι → H := fun j => D (σ (e j)) (e j)
  have he (j : ι) : ‖e j‖ = 1 := e.orthonormal.norm_eq_one j
  have hb (j : ι) : ‖b j‖ ≤ ‖D‖ * ‖σ‖ := by
    calc
      ‖b j‖ ≤ ‖D (σ (e j))‖ * ‖e j‖ := (D (σ (e j))).le_opNorm _
      _ = ‖D (σ (e j))‖ := by rw [he, mul_one]
      _ ≤ ‖D‖ * ‖σ (e j)‖ := D.le_opNorm _
      _ ≤ ‖D‖ * ‖σ‖ := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg D)
        simpa only [he, mul_one] using σ.le_opNorm (e j)
  have ha (j : ι) :
      D (σ (Real.sqrt (q j) • e j)) (Real.sqrt (q j) • e j) = q j • b j := by
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul,
      Real.mul_self_sqrt (hq j), b]
  simp only [ha]
  have hbound (j : ι) : ‖q j • b j‖ ≤ (‖D‖ * ‖σ‖) * q j := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq j), mul_comm (‖D‖ * ‖σ‖)]
    exact mul_le_mul_of_nonneg_left (hb j) (hq j)
  have hc : Summable (fun j => (‖D‖ * ‖σ‖) * q j) := hs.mul_left _
  have hn : Summable (fun j => ‖q j • b j‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) hbound hc
  refine ⟨hn, ?_, ?_, ?_⟩
  · have hdiag (j : ι) : D (σ (Q (e j))) (e j) = q j • b j := by
      simp only [hQ, map_smul, ContinuousLinearMap.smul_apply, b]
    simp only [hdiag]
  · have ht : ‖∑' j, q j • b j‖ ≤ (‖D‖ * ‖σ‖) * ∑' j, q j := by
      calc
        ‖∑' j, q j • b j‖ ≤ ∑' j, ‖q j • b j‖ := norm_tsum_le_tsum_norm hn
        _ ≤ ∑' j, (‖D‖ * ‖σ‖) * q j := hn.tsum_le_tsum hbound hc
        _ = _ := tsum_mul_left
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  · intro ℓ
    change ℓ ((1 / 2 : ℝ) • (∑' j, q j • b j)) =
      (1 / 2 : ℝ) * (∑' j, q j * ℓ (b j))
    rw [map_smul, ℓ.map_tsum hn.of_norm]
    simp only [map_smul, smul_eq_mul]
