import OMAStatements.S_mo_411905

-- Problem: Extension of the Gershgorin circle theorem for symmetric matrices and localization of positive eigenvalues
-- Upstream: formal-conjectures statements/mo-411905.lean:0 (declaration OMA.S_mo_411905.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Part 1 (weighted Gershgorin): take an eigenvector `v` and an index `i` maximizing `‖v i‖ / w i`.
Row `i` of the eigen-equation gives `‖μ - A i i‖ * ‖v i‖ ≤ Σ_{j≠i} |A i j| ‖v j‖
  ≤ (‖v i‖ / w i) Σ_{j≠i} |A i j| w j < A i i * ‖v i‖`, so `‖μ - A i i‖ < A i i` and `Re μ > 0`.
Part 2: `A = !![1, 2; 2, 10]`, `w = ![3, 1]`: row 0 violates plain dominance (1 < 2) but
`2·1 < 1·3` and `2·3 < 10·1`.
-/

namespace OMA.MO411905
open OMA.S_mo_411905

theorem part1 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hw : ∃ w, weightedDominance A w) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ) :
    0 < μ.re := by
  obtain ⟨w, hwpos, hdom⟩ := hw
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have heq : Matrix.mulVec (A.map Complex.ofReal) v = μ • v := by
    have := hv.apply_eq_smul
    simpa [Matrix.toLin'_apply] using this
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    exact hv0 (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
  have : Nonempty (Fin n) := ⟨k⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖ / w j)
    Finset.univ_nonempty
  have hwi := hwpos i
  have hvk : 0 < ‖v k‖ / w k := div_pos (norm_pos_iff.2 hk) (hwpos k)
  have hc : 0 < ‖v i‖ / w i := lt_of_lt_of_le hvk (hi k (Finset.mem_univ _))
  have hvi : 0 < ‖v i‖ := by
    have := hc
    rwa [div_pos_iff_of_pos_right hwi] at this
  -- row i of the eigen-equation
  have hrow : ∑ j, (A i j : ℂ) * v j = μ * v i := by
    have := congrFun heq i
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using this
  have hsplit : (μ - (A i i : ℂ)) * v i = ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j := by
    have h2 := Finset.add_sum_erase Finset.univ (fun j => (A i j : ℂ) * v j) (Finset.mem_univ i)
    rw [hrow] at h2
    linear_combination -h2
  have hbound : ‖μ - (A i i : ℂ)‖ * ‖v i‖ < A i i * ‖v i‖ := by
    calc ‖μ - (A i i : ℂ)‖ * ‖v i‖ = ‖(μ - (A i i : ℂ)) * v i‖ := (norm_mul _ _).symm
      _ = ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j‖ := by rw [hsplit]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖(A i j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, |A i j| * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * (w j * (‖v i‖ / w i)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have := hi j (Finset.mem_univ _)
          rw [div_le_iff₀ (hwpos j)] at this
          linarith [mul_comm (‖v i‖ / w i) (w j)]
      _ = (‖v i‖ / w i) * ∑ j ∈ Finset.univ.erase i, |A i j| * w j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ < (‖v i‖ / w i) * (A i i * w i) := mul_lt_mul_of_pos_left (hdom i) hc
      _ = A i i * ‖v i‖ := by field_simp
  have hlt : ‖μ - (A i i : ℂ)‖ < A i i := lt_of_mul_lt_mul_right hbound hvi.le
  have hre : |(μ - (A i i : ℂ)).re| ≤ ‖μ - (A i i : ℂ)‖ := Complex.abs_re_le_norm _
  have hre2 : (μ - (A i i : ℂ)).re = μ.re - A i i := by simp
  rw [hre2] at hre
  have := neg_abs_le (μ.re - A i i)
  linarith

theorem part2 : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧
      (∀ i, 0 < A i i) ∧ (∃ i, A i i < rowRadius A i) ∧
      ∃ w, weightedDominance A w := by
  have e0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  refine ⟨!![1, 2; 2, 10], ?_, ?_, ⟨0, ?_⟩, ⟨![3, 1], ?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro i
    fin_cases i <;> norm_num
  · simp only [rowRadius, e0, Finset.sum_singleton]
    norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i
    · show ∑ j ∈ Finset.univ.erase (0 : Fin 2), _ < _
      rw [e0, Finset.sum_singleton]
      norm_num
    · show ∑ j ∈ Finset.univ.erase (1 : Fin 2), _ < _
      rw [e1, Finset.sum_singleton]
      norm_num

end OMA.MO411905

theorem OMA.solution : type_of% @OMA.S_mo_411905.main :=
  ⟨fun n A _ hw μ hμ => OMA.MO411905.part1 n A hw μ hμ, OMA.MO411905.part2⟩
