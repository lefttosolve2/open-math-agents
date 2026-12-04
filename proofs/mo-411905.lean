import OMAStatements.S_mo_411905
import Mathlib

open OMA.S_mo_411905

theorem OMA.gersh411905 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 < w i) (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| * w j < A i i * w i)
    (μ : ℂ) (v : Fin n → ℂ) (hv0 : v ≠ 0)
    (hMv : ∀ i, ∑ j, ((A i j : ℝ) : ℂ) * v j = μ * v i) : 0 < μ.re := by
  obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hv0 (funext hcon)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖ / w i)
    ⟨j0, Finset.mem_univ _⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = ‖v i‖ / w i := ⟨_, rfl⟩
  rw [← htdef] at hi
  have ht : 0 < t := lt_of_lt_of_le (div_pos (norm_pos_iff.2 hj0) (hw0 j0)) (hi j0 (Finset.mem_univ _))
  have hle : ∀ j, ‖v j‖ ≤ t * w j := fun j => by
    have h := hi j (Finset.mem_univ j)
    rwa [div_le_iff₀ (hw0 j)] at h
  have hvi : ‖v i‖ = t * w i := by
    rw [htdef, div_mul_cancel₀ _ (hw0 i).ne']
  have hsplit : (μ - ((A i i : ℝ) : ℂ)) * v i
      = ∑ j ∈ Finset.univ.erase i, ((A i j : ℝ) : ℂ) * v j := by
    have h := hMv i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h
    linear_combination (-1 : ℂ) * h
  have hnorm : ‖μ - ((A i i : ℝ) : ℂ)‖ * ‖v i‖
      ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * ‖v j‖ := by
    rw [← norm_mul, hsplit]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hlt : ∑ j ∈ Finset.univ.erase i, |A i j| * ‖v j‖ < A i i * ‖v i‖ := by
    calc ∑ j ∈ Finset.univ.erase i, |A i j| * ‖v j‖
        ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * (t * w j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) (abs_nonneg _)
      _ = t * ∑ j ∈ Finset.univ.erase i, |A i j| * w j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ < t * (A i i * w i) := mul_lt_mul_of_pos_left (hdom i) ht
      _ = A i i * ‖v i‖ := by
          rw [hvi]
          ring
  have hvpos : 0 < ‖v i‖ := by
    rw [hvi]
    exact mul_pos ht (hw0 i)
  have hlt2 : ‖μ - ((A i i : ℝ) : ℂ)‖ < A i i :=
    lt_of_mul_lt_mul_right (hnorm.trans_lt hlt) hvpos.le
  have hre : -(‖μ - ((A i i : ℝ) : ℂ)‖) ≤ (μ - ((A i i : ℝ) : ℂ)).re := by
    have h1 := Complex.abs_re_le_norm (μ - ((A i i : ℝ) : ℂ))
    have h2 := neg_abs_le (μ - ((A i i : ℝ) : ℂ)).re
    linarith
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  constructor
  · rintro n A - ⟨w, hw0, hdom⟩ μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine OMA.gersh411905 n A w hw0 hdom μ v hv.2 fun i => ?_
    have h := congrFun hv.apply_eq_smul i
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using h
  · have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    refine ⟨!![1, 2; 2, 9], ?_, ?_, ⟨0, ?_⟩, ![3, 1], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> norm_num
    · unfold rowRadius
      rw [e0, Finset.sum_singleton]
      norm_num
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> norm_num
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · rw [e0, Finset.sum_singleton]
        norm_num
      · rw [e1, Finset.sum_singleton]
        norm_num
