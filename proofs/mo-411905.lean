import OMAStatements.S_mo_411905
open OMA.S_mo_411905
namespace OMAAux_S_mo_411905

theorem main_aux :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
      (∃ w, weightedDominance A w) →
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ →
        0 < μ.re) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧
      (∀ i, 0 < A i i) ∧ (∃ i, A i i < rowRadius A i) ∧
      ∃ w, weightedDominance A w)  := by
  constructor
  · intro n A _ ⟨w, hw, hdom⟩ μ hμ
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := Function.ne_iff.mp hx.2
    obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖ / w j) ⟨k, Finset.mem_univ k⟩
    set t : ℝ := ‖x i‖ / w i with ht
    have tpos : 0 < t :=
      lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hk) (hw k)) (hmax k (Finset.mem_univ k))
    have xi : ‖x i‖ = t * w i := by rw [ht, div_mul_cancel₀ _ (hw i).ne']
    have bound : ∀ j, ‖x j‖ ≤ t * w j := by
      intro j
      have := hmax j (Finset.mem_univ j)
      rwa [div_le_iff₀ (hw j)] at this
    have eig : ∑ j, (A i j : ℂ) * x j = μ * x i := by
      have h := congrFun hx.apply_eq_smul i
      rw [Matrix.toLin'_apply] at h
      exact h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at eig
    have e : (μ - (A i i : ℂ)) * x i = ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * x j := by
      linear_combination -eig
    have le : ‖μ - (A i i : ℂ)‖ * (t * w i) ≤ t * ∑ j ∈ Finset.univ.erase i, |A i j| * w j := by
      rw [← xi, ← norm_mul, e, Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound j) (abs_nonneg _)
    have lt : ‖μ - (A i i : ℂ)‖ < A i i := by
      have h2 : t * ∑ j ∈ Finset.univ.erase i, |A i j| * w j < t * (A i i * w i) :=
        mul_lt_mul_of_pos_left (hdom i) tpos
      have h3 : ‖μ - (A i i : ℂ)‖ * (t * w i) < A i i * (t * w i) := by
        refine lt_of_le_of_lt le (lt_of_lt_of_eq h2 ?_)
        ring
      exact lt_of_mul_lt_mul_right h3 (mul_pos tpos (hw i)).le
    have h4 := Complex.abs_re_le_norm (μ - (A i i : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h4
    have h5 := (abs_le.mp h4).1
    linarith
  · refine ⟨!![1, 2; 2, 5], ?_, ?_, ⟨0, ?_⟩, ![11 / 5, 1], ?_, ?_⟩
    · refine Matrix.IsSymm.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> rfl
    · intro i
      fin_cases i <;> norm_num
    · have e : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      unfold rowRadius
      rw [e, Finset.sum_singleton]
      norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro i
      have e0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      have e1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      fin_cases i
      · simp only [Fin.zero_eta]
        rw [e0, Finset.sum_singleton]
        norm_num
      · simp only [Fin.mk_one]
        rw [e1, Finset.sum_singleton]
        norm_num
end OMAAux_S_mo_411905

theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by exact @OMAAux_S_mo_411905.main_aux
