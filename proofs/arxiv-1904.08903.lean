import OMAStatements.S_arxiv_1904_08903

open OMA.S_arxiv_1904_08903 Matrix Polynomial

private theorem normal_matrix {n w} (S : Finset (Label n w)) :
    normals S = (incidence S).mulVecLin := by
  classical
  ext x e
  simp [normals, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, incidence,
    add_mul, Finset.sum_add_distrib, ite_mul]

private theorem height_test {n w : ℕ} (S : Finset (Label n w)) :
    heights S ∈ (normals S).range ↔ (incidence S).rank = (augmented S).rank := by
  classical
  let U := Submodule.span ℝ (Set.range (incidence S).col)
  let V := Submodule.span ℝ (Set.range (augmented S).col)
  have incl : U ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨some j, rfl⟩
  have memV : heights S ∈ V := Submodule.subset_span ⟨none, rfl⟩
  rw [normal_matrix, Matrix.range_mulVecLin]
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  change heights S ∈ U ↔ Module.finrank ℝ U = Module.finrank ℝ V
  constructor
  · intro h
    have back : V ≤ U := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      cases j with
      | none => exact h
      | some i => exact Submodule.subset_span ⟨i,rfl⟩
    rw [le_antisymm incl back]
  · intro h
    have eq := Submodule.eq_of_le_of_finrank_eq incl h
    exact eq.symm ▸ memV

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08903.main := by
  classical
  intro n l m _
  unfold charPoly
  apply Finset.sum_congr rfl
  intro S _
  have shift : (∃ x : Fin n → ℝ, ∀ e : S,
      x e.val.1.val.1 + x e.val.1.val.2 = (heights S e) - l) ↔
      heights S ∈ (normals S).range := by
    constructor
    · rintro ⟨x,h⟩
      refine ⟨fun i => x i + (l : ℝ)/2, ?_⟩
      ext e
      change x _ + _ + (x _ + _) = _
      linarith [h e]
    · rintro ⟨x,h⟩
      refine ⟨fun i => x i - (l : ℝ)/2, ?_⟩
      intro e
      have := congrFun h e
      change x _ + x _ = _ at this
      linarith
  rw [shift, height_test]
  have h := (normals S).finrank_range_add_finrank_ker
  rw [normal_matrix] at h
  change (incidence S).rank + _ = _ at h
  simp only [Module.finrank_pi, Fintype.card_fin] at h
  rw [normal_matrix]
  have e : Module.finrank ℝ ↥((incidence S).mulVecLin.ker) = n - (incidence S).rank := by omega
  rw [e]
  split_ifs <;> rfl
