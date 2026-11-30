import OMAStatements.S_arxiv_2602_04034

open scoped BigOperators

open OMA.S_arxiv_2602_04034

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_04034.main := by
  classical
  intro A R B _ _ _ _ ops k h n
  obtain ⟨t, c, g, hg, h⟩ := h n
  refine ⟨t, c, g, hg, ?_⟩
  intro f x
  have coefficient (y : Fin n → A) :
      (∑ i, if g i x = y then c i else 0) = if x = y then 1 else 0 := by
    simpa only [smul_eq_mul, mul_ite, mul_one, mul_zero] using
      h (fun z ↦ if z = y then (1 : R) else 0) x
  calc
    (∑ i, c i • f (g i x)) =
        ∑ i, ∑ y : Fin n → A, (if g i x = y then c i else 0) • f y := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (g i x)]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    _ = ∑ y : Fin n → A, (if x = y then (1 : R) else 0) • f y := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, coefficient]
    _ = f x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
