import OMAStatements.S_mo_411905
import Mathlib

-- Credit: @Oceanswave
/-! Direct proof of `mo-411905`: for any eigenvalue `μ` with eigenvector `v ≠ 0`, choosing an index
`i` maximizing `‖v i‖ / w i` yields `‖μ - A i i‖ < A i i` from weighted diagonal dominance and
hence `0 < μ.re`; for the converse example, the symmetric matrix `[[1, 2], [2, 10]]` satisfies
`A 0 0 < rowRadius A 0` yet is strictly diagonally dominant with weights `(3, 1)`. -/

open OMA.S_mo_411905 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  constructor
  · intro n A _ ⟨w, hwpos, hdom⟩ μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv.2
    obtain ⟨i, _, himax⟩ :=
      Finset.exists_max_image Finset.univ (fun j => ‖v j‖ / w j) ⟨i₀, Finset.mem_univ i₀⟩
    have hvi0 : 0 < ‖v i₀‖ / w i₀ := div_pos (norm_pos_iff.mpr hi₀) (hwpos i₀)
    have hvi_div : 0 < ‖v i‖ / w i := lt_of_lt_of_le hvi0 (himax i₀ (Finset.mem_univ i₀))
    have hvi_pos : 0 < ‖v i‖ := by
      have hmul := mul_pos hvi_div (hwpos i)
      rwa [div_mul_cancel₀ _ (hwpos i).ne'] at hmul
    have heq : (μ - (A i i : ℂ)) * v i = ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j := by
      have hmul := congr_fun hv.apply_eq_smul i
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Pi.smul_apply, smul_eq_mul] at hmul
      rw [← Finset.add_sum_erase Finset.univ (fun j => (A i j : ℂ) * v j) (Finset.mem_univ i)]
        at hmul
      linear_combination -hmul
    have hnorm_lt : ‖μ - (A i i : ℂ)‖ * ‖v i‖ < A i i * ‖v i‖ := by
      calc ‖μ - (A i i : ℂ)‖ * ‖v i‖
          = ‖(μ - (A i i : ℂ)) * v i‖ := (norm_mul _ _).symm
        _ = ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j‖ := congr_arg norm heq
        _ ≤ ∑ j ∈ Finset.univ.erase i, ‖(A i j : ℂ) * v j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.univ.erase i, |A i j| * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * ((‖v i‖ / w i) * w j) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj : ‖v j‖ ≤ (‖v i‖ / w i) * w j :=
              (div_le_iff₀ (hwpos j)).mp (himax j (Finset.mem_univ j))
            exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
        _ = (‖v i‖ / w i) * ∑ j ∈ Finset.univ.erase i, |A i j| * w j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ < (‖v i‖ / w i) * (A i i * w i) := mul_lt_mul_of_pos_left (hdom i) hvi_div
        _ = A i i * ‖v i‖ := by
            rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (hwpos i).ne', mul_comm]
    have hlt : ‖μ - (A i i : ℂ)‖ < A i i := lt_of_mul_lt_mul_right hnorm_lt hvi_pos.le
    have hre : |(μ - (A i i : ℂ)).re| ≤ ‖μ - (A i i : ℂ)‖ := Complex.abs_re_le_norm _
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    have hneg : A i i - μ.re ≤ |μ.re - A i i| := by
      have := neg_le_abs (μ.re - A i i)
      linarith
    linarith
  · let A : Matrix (Fin 2) (Fin 2) ℝ :=
      fun i j => if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 2 else 10)
    let w : Fin 2 → ℝ := fun i => if i = 0 then 3 else 1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have herase0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have herase1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    refine ⟨A, ?_, ?_, ?_, w, ?_, ?_⟩
    · ext i j
      rw [Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp [A]
    · rw [Fin.forall_fin_two]
      constructor <;> (simp only [A, if_pos rfl, if_neg h10]; norm_num)
    · refine ⟨0, ?_⟩
      rw [rowRadius, herase0, Finset.sum_singleton]
      simp only [A, if_pos rfl, if_neg h10]
      norm_num
    · rw [Fin.forall_fin_two]
      constructor <;> (simp only [w, if_pos rfl, if_neg h10]; norm_num)
    · rw [Fin.forall_fin_two]
      constructor
      · rw [herase0, Finset.sum_singleton]
        simp only [A, w, if_pos rfl, if_neg h10]
        norm_num
      · rw [herase1, Finset.sum_singleton]
        simp only [A, w, if_pos rfl, if_neg h10]
        norm_num
