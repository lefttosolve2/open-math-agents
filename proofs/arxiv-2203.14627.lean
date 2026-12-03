import OMAStatements.S_arxiv_2203_14627

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_14627.main := by
  intro m n r
  have hvec (a : Fin (m+1) → ℝ) (ha : ∑ i, a i = 1) :
      (∑ i, a i • r i) = r 0 + ∑ i : Fin m, a i.succ • (r i.succ-r 0) := by
    rw [Fin.sum_univ_succ] at ha ⊢
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    have h₀ : a 0 = 1-∑ i : Fin m, a i.succ := by linarith
    rw [h₀,sub_smul,one_smul]
    abel
  let N (v : EuclideanSpace ℝ (Fin n)) := ‖v‖
  ext v
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨fun i => a i.succ,congrArg N (hvec a ha).symm⟩
  · rintro ⟨w,rfl⟩
    let a : Fin (m+1) → ℝ := Fin.cons (1-∑ i, w i) w
    have ha : ∑ i, a i = 1 := by
      rw [Fin.sum_univ_succ]
      simp [a]
    refine ⟨a,ha,?_⟩
    have h := congrArg N (hvec a ha).symm
    simpa only [a,Fin.cons_succ] using h
