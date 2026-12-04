import OMAStatements.S_mo_175866

open OMA.S_mo_175866 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_175866.main := by
  intro d n P
  refine ⟨⟨fun ⟨l, hl⟩ => ?_, fun ⟨a, u, h⟩ => ?_⟩, fun j hj ⟨l, hl⟩ i k => ?_⟩
  · by_cases hall : ∀ j, l j = 0
    · refine ⟨fun _ => 0, fun _ => 0, fun i k => ?_⟩
      have h0 : P i ⬝ᵥ P i = 0 := by
        have := hl i i
        simp only [covariance] at this
        rw [this, hall i, zero_mul]
      have := (dotProduct_self_eq_zero).mp h0
      simp [this]
    · push Not at hall
      obtain ⟨j0, hj0⟩ := hall
      refine ⟨l, fun k => P j0 k / l j0, fun i k => ?_⟩
      set u : Fin n → ℝ := fun k => P j0 k / l j0 with hu
      have hPu : ∀ i, P i ⬝ᵥ u = l i := by
        intro i
        have : u = (l j0)⁻¹ • P j0 := by
          funext k; simp [hu, div_eq_inv_mul]
        rw [this, dotProduct_smul]
        have := hl i j0
        simp only [covariance] at this
        rw [this, smul_eq_mul]
        field_simp
      have huu : u ⬝ᵥ u = 1 := by
        have : u = (l j0)⁻¹ • P j0 := by
          funext k; simp [hu, div_eq_inv_mul]
        calc u ⬝ᵥ u = ((l j0)⁻¹ • P j0) ⬝ᵥ u := by rw [← this]
          _ = 1 := by
            rw [smul_dotProduct, hPu, smul_eq_mul]
            field_simp
      have hzero : (P i - l i • u) ⬝ᵥ (P i - l i • u) = 0 := by
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          smul_dotProduct, dotProduct_smul, dotProduct_comm u (P i), hPu, huu]
        have := hl i i
        simp only [covariance] at this
        rw [this]
        simp only [smul_eq_mul]
        ring
      have := (dotProduct_self_eq_zero).mp hzero
      have := congrFun this k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      linarith
  · refine ⟨fun i => a i * Real.sqrt (u ⬝ᵥ u), fun i j => ?_⟩
    have hP : ∀ i, P i = a i • u := fun i => funext fun k => by simp [h i k]
    have hs : Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u) = u ⬝ᵥ u :=
      Real.mul_self_sqrt (by unfold dotProduct; exact Finset.sum_nonneg fun k _ => mul_self_nonneg _)
    simp only [covariance]
    rw [hP i, hP j, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc a i * (a j * (u ⬝ᵥ u)) = a i * (a j * (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u))) := by
          rw [hs]
      _ = _ := by ring
  · have hs : Real.sqrt (covariance P j j) * Real.sqrt (covariance P j j) = covariance P j j :=
      Real.mul_self_sqrt hj.le
    have hsp : 0 < Real.sqrt (covariance P j j) := Real.sqrt_pos.mpr hj
    have hjj := hl j j
    have hlj : l j ≠ 0 := by
      intro h0; rw [hjj, h0, zero_mul] at hj; exact lt_irrefl 0 hj
    rw [div_mul_div_comm, hs, hl i j, hl k j, hl i k, hjj]
    field_simp
