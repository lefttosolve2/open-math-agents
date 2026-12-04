import OMAStatements.S_mo_231738

open OMA.S_mo_231738 Filter
open scoped Matrix Topology

namespace OMA.Mo231738

def vectors : Fin 4 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

lemma vectors_injective : Function.Injective vectors := by
  intro a b h
  have hcoords : vectors a 0 = vectors b 0 ∧ vectors a 1 = vectors b 1 :=
    ⟨congrFun h 0, congrFun h 1⟩
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [vectors, Matrix.cons_val] at hcoords

lemma vectors_nonzero (a : Fin 4) : vectors a ≠ 0 := by
  intro h
  have hcoords : vectors a 0 = 0 ∧ vectors a 1 = 0 := ⟨congrFun h 0, congrFun h 1⟩
  fin_cases a <;> norm_num [vectors, Matrix.cons_val] at hcoords

lemma vectors_span : Submodule.span ℝ (Set.range vectors) = ⊤ := by
  apply top_unique
  intro x _
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨![x 0, x 1, 0, 0], ?_⟩
  funext i
  fin_cases i <;>
    simp [Fin.sum_univ_four, vectors, Matrix.cons_val, Pi.smul_apply]

lemma vectors_not_pairwise_orthogonal :
    ¬ Pairwise (fun a b => vectors a ⬝ᵥ vectors b = 0) := by
  intro h
  have h₀₂ := h (i := 0) (j := 2) (by decide)
  norm_num [vectors, dotProduct, Fin.sum_univ_two, Matrix.cons_val_two] at h₀₂

lemma step_initial : step vectors (initial 2) = initial 2 := by
  ext i j
  simp only [step, initial, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_apply,
    dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [vectors, Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three]

lemma rank_initial : (initial 2).rank = 2 := by
  have hdet : (initial 2).det ≠ 0 := by
    norm_num [initial, Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simpa using Matrix.rank_of_det_ne_zero hdet

end OMA.Mo231738

open OMA.Mo231738

theorem OMA.solution : type_of% @OMA.S_mo_231738.main := by
  intro h
  obtain ⟨L, _, _, hrank, hlim⟩ := h 2 4 (by decide) (by decide) vectors
    vectors_injective vectors_nonzero vectors_span vectors_not_pairwise_orthogonal
  have hconstant : Tendsto (fun k : ℕ => (step vectors)^[k] (initial 2)) atTop
      (𝓝 (initial 2)) := by
    simpa only [Function.iterate_fixed step_initial] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => initial 2) atTop (𝓝 (initial 2)))
  rw [tendsto_nhds_unique hlim hconstant, rank_initial] at hrank
  exact (by decide : (2 : ℕ) ≠ 1) hrank
