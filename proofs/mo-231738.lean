import OMAStatements.S_mo_231738

open OMA.S_mo_231738 Filter
open scoped Matrix Topology

private def frame : Fin 4 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

private theorem frame_injective : Function.Injective frame := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | have h₀ := congrFun h (0 : Fin 2)
      have h₁ := congrFun h (1 : Fin 2)
      norm_num [frame] at h₀ <;> norm_num [frame] at h₁

private theorem frame_nonzero (i : Fin 4) : frame i ≠ 0 := by
  intro h
  fin_cases i <;> have h₀ := congrFun h (0 : Fin 2) <;>
    have h₁ := congrFun h (1 : Fin 2) <;> norm_num [frame] at h₀ <;> norm_num [frame] at h₁

private theorem frame_spans : Submodule.span ℝ (Set.range frame) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℝ (Fin 2)).span_eq]
  apply Submodule.span_le.2
  rintro _ ⟨i, rfl⟩
  apply Submodule.subset_span
  fin_cases i
  · refine ⟨0, ?_⟩
    funext j
    fin_cases j <;> norm_num [frame, Pi.basisFun_apply, Pi.single_apply]
  · refine ⟨1, ?_⟩
    funext j
    fin_cases j <;> norm_num [frame, Pi.basisFun_apply, Pi.single_apply]

private theorem frame_not_orthogonal : ¬ Pairwise (fun i j => frame i ⬝ᵥ frame j = 0) := by
  intro h
  have h02 := h (i := (0 : Fin 4)) (j := 2) (by decide)
  have h₀ : frame 0 = ![1, 0] := rfl
  have h₂ : frame 2 = ![1, 1] := rfl
  change frame (0 : Fin 4) ⬝ᵥ frame (2 : Fin 4) = 0 at h02
  rw [h₀, h₂] at h02
  norm_num [dotProduct, Fin.sum_univ_two] at h02

private theorem frame_fixed : step frame (initial 2) = initial 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [step, initial, frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

theorem OMA.solution : type_of% @OMA.S_mo_231738.main := by
  intro predicted
  obtain ⟨L, _, hProjection, _, hLimit⟩ :=
    predicted 2 4 (by decide) (by decide) frame frame_injective frame_nonzero
      frame_spans frame_not_orthogonal
  have hConstant (k : ℕ) : (step frame)^[k] (initial 2) = initial 2 :=
    Function.iterate_fixed frame_fixed k
  have hInitial : Tendsto (fun k : ℕ => (step frame)^[k] (initial 2)) atTop (𝓝 (initial 2)) := by
    simp only [hConstant]
    exact tendsto_const_nhds
  have hL : L = initial 2 := tendsto_nhds_unique hLimit hInitial
  rw [hL] at hProjection
  have h00 := congrFun (congrFun hProjection (0 : Fin 2)) (0 : Fin 2)
  norm_num [initial, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00
