import OMAStatements.S_mo_411905

open OMA.S_mo_411905

theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  constructor
  · intro n A _ hwd μ hμ
    rcases hwd with ⟨w, hw_pos, hw_dom⟩
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv.2
    have hAv : ∀ i : Fin n, ∑ j : Fin n, (A i j : ℂ) * v j = μ * v i := by
      intro i
      have h := congrFun hv.apply_eq_smul i
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using h
    have hex_nz : ∃ k : Fin n, v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    rcases hex_nz with ⟨k₀, hk₀⟩
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
    obtain ⟨i, _, hi_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun j => ‖v j‖ / w j) hne
    let M : ℝ := ‖v i‖ / w i
    have hM_pos : 0 < M := by
      have hk_pos : 0 < ‖v k₀‖ / w k₀ := div_pos (norm_pos_iff.mpr hk₀) (hw_pos k₀)
      exact lt_of_lt_of_le hk_pos (hi_max k₀ (Finset.mem_univ k₀))
    have hMw_eq : M * w i = ‖v i‖ := div_mul_cancel₀ _ (ne_of_gt (hw_pos i))
    have hvi_pos : 0 < ‖v i‖ := by
      rw [← hMw_eq]
      exact mul_pos hM_pos (hw_pos i)
    have hbound : ∀ j : Fin n, ‖v j‖ ≤ M * w j := by
      intro j
      exact (div_le_iff₀ (hw_pos j)).mp (hi_max j (Finset.mem_univ j))
    have hsum_eq :
        (A i i : ℂ) * v i + ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j = μ * v i :=
      (Finset.add_sum_erase Finset.univ (fun j => (A i j : ℂ) * v j) (Finset.mem_univ i)).trans
        (hAv i)
    have hdiff_eq : (μ - (A i i : ℂ)) * v i = ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j := by
      linear_combination -hsum_eq
    have hnorm_lt : ‖μ - (A i i : ℂ)‖ * ‖v i‖ < A i i * ‖v i‖ := by
      calc
        ‖μ - (A i i : ℂ)‖ * ‖v i‖
            = ‖(μ - (A i i : ℂ)) * v i‖ := (norm_mul _ _).symm
        _ = ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j‖ := by rw [hdiff_eq]
        _ ≤ ∑ j ∈ Finset.univ.erase i, ‖(A i j : ℂ) * v j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.univ.erase i, |A i j| * ‖v j‖ := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * (M * w j) := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              exact mul_le_mul_of_nonneg_left (hbound j) (abs_nonneg _)
        _ = M * ∑ j ∈ Finset.univ.erase i, |A i j| * w j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => by ring)
        _ < M * (A i i * w i) := mul_lt_mul_of_pos_left (hw_dom i) hM_pos
        _ = A i i * (M * w i) := by ring
        _ = A i i * ‖v i‖ := by rw [hMw_eq]
    have hdist_lt : ‖μ - (A i i : ℂ)‖ < A i i :=
      lt_of_mul_lt_mul_right hnorm_lt (le_of_lt hvi_pos)
    have hre_abs : |μ.re - A i i| < A i i := by
      have h1 : |(μ - (A i i : ℂ)).re| ≤ ‖μ - (A i i : ℂ)‖ := Complex.abs_re_le_norm _
      have h2 : (μ - (A i i : ℂ)).re = μ.re - A i i := by simp
      rw [h2] at h1
      exact lt_of_le_of_lt h1 hdist_lt
    have hre_lt := abs_lt.mp hre_abs
    linarith
  · let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![2, 5]]
    refine ⟨A, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i
      fin_cases i <;> norm_num [A]
    · refine ⟨0, ?_⟩
      unfold rowRadius
      have her : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      rw [her]
      norm_num [A]
    · refine ⟨![9, 4], ?_, ?_⟩
      · intro i
        fin_cases i <;> norm_num
      · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · have her : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
          rw [her]
          norm_num [A]
        · have her : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
          rw [her]
          norm_num [A]
