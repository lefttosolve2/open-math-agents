import OMAStatements.S_mo_411905

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  constructor
  · intro n A _ ⟨w, hwpos, hwdom⟩ μ hμ
    -- Extract nonzero eigenvector v : Fin n → ℂ with (A.map ofReal) *ᵥ v = μ • v
    obtain ⟨v, hv_eig⟩ := hμ.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv_eig.2
    have hv_eq : (A.map Complex.ofReal) *ᵥ v = μ • v := by
      simpa [Matrix.toLin'_apply] using hv_eig.apply_eq_smul
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hv_ne
      ext i
      exact absurd (Finset.mem_univ i) (h ▸ Finset.notMem_empty i)
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖ / w j) hne_univ
    have hvi_pos : 0 < ‖v i‖ := by
      by_contra h0
      have hvi0 : ‖v i‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      apply hv_ne
      ext j
      have hj : ‖v j‖ / w j ≤ 0 := by
        have := hi j (Finset.mem_univ j)
        rwa [hvi0, zero_div] at this
      have hj0 : ‖v j‖ ≤ 0 := by
        have := (div_le_iff₀ (hwpos j)).mp hj
        simpa using this
      exact norm_eq_zero.mp (le_antisymm hj0 (norm_nonneg _))
    have hrow := congrFun hv_eq i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
    have hdiff : ((A i i : ℂ) - μ) * v i = - ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j := by
      linear_combination hrow
    have hnorm_eq : ‖(A i i : ℂ) - μ‖ * ‖v i‖ =
        ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j‖ := by
      rw [← norm_mul, hdiff, norm_neg]
    have hsum_le : ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j‖ ≤
        (∑ j ∈ Finset.univ.erase i, |A i j| * w j) * (‖v i‖ / w i) := by
      calc ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j‖
          ≤ ∑ j ∈ Finset.univ.erase i, ‖(A i j : ℂ) * v j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.univ.erase i, |A i j| * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * (w j * (‖v i‖ / w i)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj := hi j (Finset.mem_univ j)
            have hj' : ‖v j‖ ≤ w j * (‖v i‖ / w i) := by
              have := (div_le_iff₀ (hwpos j)).mp hj
              linarith
            exact mul_le_mul_of_nonneg_left hj' (abs_nonneg _)
        _ = (∑ j ∈ Finset.univ.erase i, |A i j| * w j) * (‖v i‖ / w i) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
    have hstrict : (∑ j ∈ Finset.univ.erase i, |A i j| * w j) * (‖v i‖ / w i) <
        A i i * ‖v i‖ := by
      have h1 := mul_lt_mul_of_pos_right (hwdom i) (div_pos hvi_pos (hwpos i))
      have h2 : A i i * w i * (‖v i‖ / w i) = A i i * ‖v i‖ := by
        field_simp [(hwpos i).ne']
      linarith
    have hnorm_lt : ‖(A i i : ℂ) - μ‖ < A i i := by
      have hprod_lt : ‖(A i i : ℂ) - μ‖ * ‖v i‖ < A i i * ‖v i‖ := by linarith
      exact lt_of_mul_lt_mul_right hprod_lt hvi_pos.le
    have hre_le : A i i - μ.re ≤ ‖(A i i : ℂ) - μ‖ := by
      have h1 : ((A i i : ℂ) - μ).re = A i i - μ.re := by simp
      rw [← h1]
      exact Complex.re_le_norm _
    linarith
  · -- Witness: A = !![1, 2; 2, 5], w = ![9, 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 5]
    let w : Fin 2 → ℝ := ![9, 4]
    refine ⟨A, ?_, ?_, ?_, ⟨w, ?_, ?_⟩⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    · intro i; fin_cases i <;> simp [A]
    · refine ⟨0, ?_⟩
      have hrad : OMA.S_mo_411905.rowRadius A 0 = 2 := by
        unfold OMA.S_mo_411905.rowRadius
        have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
        rw [herase, Finset.sum_singleton]
        norm_num [A]
      rw [hrad]
      norm_num [A]
    · intro i; fin_cases i <;> norm_num [w]
    · intro i
      fin_cases i
      · change ∑ j ∈ Finset.univ.erase (0 : Fin 2), |A 0 j| * w j < A 0 0 * w 0
        have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
        rw [herase, Finset.sum_singleton]
        norm_num [A, w]
      · change ∑ j ∈ Finset.univ.erase (1 : Fin 2), |A 1 j| * w j < A 1 1 * w 1
        have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
        rw [herase, Finset.sum_singleton]
        norm_num [A, w]
