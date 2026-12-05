import OMAStatements.S_mo_411905

/-!
Proof of `OMA.S_mo_411905.main`:
1. Weighted diagonal dominance implies every complex eigenvalue of a real
   symmetric matrix has strictly positive real part (via the weighted
   Gershgorin bound at an index maximizing `‖v j‖ / w j`).
2. The `2 × 2` symmetric matrix `!![2, 3; 3, 6]` has positive diagonal entries,
   violates unweighted strict diagonal dominance in row `0`, yet satisfies
   weighted dominance with weights `![5, 3]`.
-/

namespace OMA.P_mo_411905

open OMA.S_mo_411905

/-- Weighted Gershgorin positivity: if `A` has strictly positive `w`-weighted
diagonal dominance, every eigenvalue of `A` as a complex linear map has
strictly positive real part. -/
lemma eigenvalue_re_pos_of_weightedDominance
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (hw : weightedDominance A w) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ) :
    0 < μ.re := by
  rcases hw with ⟨hwPos, hwDom⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_eq : Matrix.toLin' (A.map Complex.ofReal) v = μ • v := hv.apply_eq_smul
  have hv_ne : v ≠ 0 := hv.2
  obtain ⟨i₀, hi₀⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv_ne
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨i, -, himax⟩ :=
    Finset.univ.exists_max_image (fun j : Fin n => ‖v j‖ / w j) hne
  have hwi : 0 < w i := hwPos i
  have hr_pos : 0 < ‖v i‖ / w i := by
    have h0 : 0 < ‖v i₀‖ / w i₀ := div_pos (norm_pos_iff.mpr hi₀) (hwPos i₀)
    exact lt_of_lt_of_le h0 (himax i₀ (Finset.mem_univ i₀))
  have hvi_pos : 0 < ‖v i‖ := (div_pos_iff_of_pos_right hwi).mp hr_pos
  have hbound : ∀ j, ‖v j‖ ≤ (‖v i‖ / w i) * w j := fun j =>
    (div_le_iff₀ (hwPos j)).mp (himax j (Finset.mem_univ j))
  have hcoord : ∑ j : Fin n, (A i j : ℂ) * v j = μ * v i := by
    have hc := congrFun hv_eq i
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using hc
  have hsplit : (A i i : ℂ) * v i + ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j =
      μ * v i := by
    rw [Finset.add_sum_erase Finset.univ (fun j => (A i j : ℂ) * v j) (Finset.mem_univ i)]
    exact hcoord
  have hdiff : (μ - (A i i : ℂ)) * v i =
      ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j := by
    linear_combination -hsplit
  have hnorm_le : ‖μ - (A i i : ℂ)‖ * ‖v i‖ ≤
      (‖v i‖ / w i) * ∑ j ∈ Finset.univ.erase i, |A i j| * w j := by
    rw [← norm_mul, hdiff]
    calc
      ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j‖
        ≤ ∑ j ∈ Finset.univ.erase i, ‖(A i j : ℂ) * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, (‖v i‖ / w i) * (|A i j| * w j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc
            |A i j| * ‖v j‖ ≤ |A i j| * ((‖v i‖ / w i) * w j) :=
              mul_le_mul_of_nonneg_left (hbound j) (abs_nonneg _)
            _ = (‖v i‖ / w i) * (|A i j| * w j) := by ring
      _ = (‖v i‖ / w i) * ∑ j ∈ Finset.univ.erase i, |A i j| * w j := by
          rw [← Finset.mul_sum]
  have hnorm_lt : ‖μ - (A i i : ℂ)‖ * ‖v i‖ < A i i * ‖v i‖ := by
    calc
      ‖μ - (A i i : ℂ)‖ * ‖v i‖
        ≤ (‖v i‖ / w i) * ∑ j ∈ Finset.univ.erase i, |A i j| * w j := hnorm_le
      _ < (‖v i‖ / w i) * (A i i * w i) :=
          mul_lt_mul_of_pos_left (hwDom i) hr_pos
      _ = A i i * ‖v i‖ := by field_simp [hwi.ne']
  have hdisc : ‖μ - (A i i : ℂ)‖ < A i i :=
    lt_of_mul_lt_mul_right hnorm_lt hvi_pos.le
  have hre_abs : |μ.re - A i i| ≤ ‖μ - (A i i : ℂ)‖ := by
    simpa using Complex.abs_re_le_norm (μ - (A i i : ℂ))
  have hre_lt : A i i - μ.re < A i i := by
    calc
      A i i - μ.re ≤ |μ.re - A i i| := by
        rw [← neg_sub μ.re (A i i)]
        exact neg_le_abs _
      _ ≤ ‖μ - (A i i : ℂ)‖ := hre_abs
      _ < A i i := hdisc
  linarith

/-- Explicit `2 × 2` symmetric matrix violating unweighted Gershgorin dominance
in row `0` while satisfying weighted dominance with `![5, 3]`. -/
lemma exists_witness_matrix :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧
      (∀ i, 0 < A i i) ∧ (∃ i, A i i < rowRadius A i) ∧
      ∃ w, weightedDominance A w := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 3; 3, 6]
  let w : Fin 2 → ℝ := ![5, 3]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  refine ⟨A, ?_, ?_, ⟨0, ?_⟩, ⟨w, ?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · intro i
    fin_cases i <;> norm_num [A]
  · simp [rowRadius, he0, A]
    norm_num
  · intro i
    fin_cases i <;> norm_num [w]
  · intro i
    fin_cases i
    · simp [he0, A, w]
      norm_num
    · simp [he1, A, w]
      norm_num

end OMA.P_mo_411905

/-- Solution to `OMA.S_mo_411905.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  refine ⟨?_, OMA.P_mo_411905.exists_witness_matrix⟩
  intro n A _ ⟨w, hw⟩ μ hμ
  exact OMA.P_mo_411905.eigenvalue_re_pos_of_weightedDominance A w hw μ hμ
