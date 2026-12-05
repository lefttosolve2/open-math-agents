import OMAStatements.S_mo_411905
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  refine ⟨?_, ?_⟩
  · rintro n A - ⟨w, hw, hdom⟩ μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    have hAv : (A.map Complex.ofReal) *ᵥ v = μ • v := by
      have := Module.End.mem_eigenspace_iff.mp hv.1
      simpa [Matrix.toLin'_apply] using this
    obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hv0 (funext h)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖ / w j)
      ⟨i0, Finset.mem_univ _⟩
    have hvi : 0 < ‖v i‖ := by
      have h1 := hi i0 (Finset.mem_univ _)
      have h2 : 0 < ‖v i0‖ / w i0 := div_pos (norm_pos_iff.mpr hi0) (hw i0)
      have h3 : 0 < ‖v i‖ / w i := lt_of_lt_of_le h2 h1
      by_contra h
      have h4 : ‖v i‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
      rw [h4, zero_div] at h3
      exact lt_irrefl _ h3
    have hrow : ∑ j, (A i j : ℂ) * v j = μ * v i := by
      have := congrFun hAv i
      simpa [Matrix.mulVec, dotProduct] using this
    have hsplit : (μ - (A i i : ℂ)) * v i = ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hrow
      linear_combination (-1 : ℂ) * hrow
    have hbound : ‖μ - (A i i : ℂ)‖ * ‖v i‖ ≤
        ∑ j ∈ Finset.univ.erase i, |A i j| * w j * (‖v i‖ / w i) := by
      rw [← norm_mul, hsplit]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h5 := hi j (Finset.mem_univ _)
      rw [div_le_iff₀ (hw j)] at h5
      linarith [h5]
    have hlt : ‖μ - (A i i : ℂ)‖ * ‖v i‖ < A i i * ‖v i‖ := by
      refine lt_of_le_of_lt hbound ?_
      rw [← Finset.sum_mul]
      have h1 := hdom i
      have h2 : 0 < ‖v i‖ / w i := div_pos hvi (hw i)
      have hwi : w i ≠ 0 := (hw i).ne'
      calc (∑ j ∈ Finset.univ.erase i, |A i j| * w j) * (‖v i‖ / w i)
          < (A i i * w i) * (‖v i‖ / w i) := mul_lt_mul_of_pos_right h1 h2
        _ = A i i * ‖v i‖ := by field_simp
    have hlt' : ‖μ - (A i i : ℂ)‖ < A i i := lt_of_mul_lt_mul_right hlt (norm_nonneg _)
    have hre : |(μ - (A i i : ℂ)).re| ≤ ‖μ - (A i i : ℂ)‖ := Complex.abs_re_le_norm _
    have h6 : (μ - (A i i : ℂ)).re = μ.re - A i i := by simp
    rw [h6] at hre
    have h7 := abs_le.mp hre
    linarith [h7.1]
  · have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    refine ⟨!![1, 2; 2, 5], ?_, ?_, ⟨0, ?_⟩, ![11, 5], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · intro i
      fin_cases i <;> simp
    · simp [OMA.S_mo_411905.rowRadius, e0]
    · intro i
      fin_cases i <;> simp
    · intro i
      fin_cases i <;> simp [e0, e1] <;> norm_num
