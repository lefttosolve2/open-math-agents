import OMAStatements.S_arxiv_2602_04034

private lemma sum_indicator_smul_aux
    {ι R B : Type} [Fintype ι] [DecidableEq ι] [Ring R] [AddCommGroup B] [Module R B]
    (f : ι → B) (a : ι) :
    f a = ∑ d, (if a = d then (1:R) else 0) • f d := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro d _ hd; simp [Ne.symm hd]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_04034.main := by
  classical
  intro A R B _ _ _ _ ops k h n
  obtain ⟨t, c, g, hminor, hformula⟩ := h n
  refine ⟨t, c, g, hminor, ?_⟩
  intro f x
  have key : ∀ d : Fin n → A,
      ∑ i, c i * (if g i x = d then (1:R) else 0) = (if x = d then (1:R) else 0) := by
    intro d
    have hd := hformula (fun y => if y = d then (1:R) else 0) x
    simpa [smul_eq_mul] using hd
  have step : ∀ i, f (g i x) = ∑ d, (if g i x = d then (1:R) else 0) • f d := by
    intro i
    exact sum_indicator_smul_aux f (g i x)
  calc ∑ i, c i • f (g i x)
      = ∑ i, c i • (∑ d, (if g i x = d then (1:R) else 0) • f d) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [step i]
    _ = ∑ i, ∑ d, (c i * (if g i x = d then (1:R) else 0)) • f d := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro d _
          rw [← mul_smul]
    _ = ∑ d, ∑ i, (c i * (if g i x = d then (1:R) else 0)) • f d := Finset.sum_comm
    _ = ∑ d, (∑ i, c i * (if g i x = d then (1:R) else 0)) • f d := by
          apply Finset.sum_congr rfl
          intro d _
          rw [← Finset.sum_smul]
    _ = ∑ d, (if x = d then (1:R) else 0) • f d := by
          apply Finset.sum_congr rfl
          intro d _
          rw [key d]
    _ = f x := (sum_indicator_smul_aux f x).symm
