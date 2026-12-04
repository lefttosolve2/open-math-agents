import OMAStatements.S_arxiv_2110_14740

private lemma HV_eq (K : Type) [Field K] (ℓ : ℕ) :
    OMA.S_arxiv_2110_14740.H K ℓ * OMA.S_arxiv_2110_14740.V K ℓ =
      OMA.S_arxiv_2110_14740.Jb K (ℓ + 1) := by
  ext i j
  simp only [Matrix.mul_apply, OMA.S_arxiv_2110_14740.H, OMA.S_arxiv_2110_14740.V,
    OMA.S_arxiv_2110_14740.Jb, Matrix.of_apply]
  by_cases hi : (i : ℕ) < ℓ
  · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
    · simp
    · intro k _ hk
      have hne : (i : ℕ) ≠ (k : ℕ) := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hi_eq : (i : ℕ) = ℓ := by omega
    have hnot : ¬ (j : ℕ) = (i : ℕ) + 1 := by omega
    rw [if_neg hnot]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : (i : ℕ) ≠ (k : ℕ) := by omega
    simp [hne]

private lemma VH_eq (K : Type) [Field K] (ℓ : ℕ) :
    OMA.S_arxiv_2110_14740.V K ℓ * OMA.S_arxiv_2110_14740.H K ℓ =
      OMA.S_arxiv_2110_14740.Jb K ℓ := by
  ext i j
  simp only [Matrix.mul_apply, OMA.S_arxiv_2110_14740.H, OMA.S_arxiv_2110_14740.V,
    OMA.S_arxiv_2110_14740.Jb, Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
  · simp [eq_comm]
  · intro k _ hk
    have hne : (k : ℕ) ≠ (i : ℕ) + 1 := fun h => hk (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14740.main := by
  intro K _ ℓ
  have hHV := HV_eq K ℓ
  have hVH := VH_eq K ℓ
  refine ⟨⟨hHV, hVH⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only
    simp
  · dsimp only
    simp [hHV, hVH]
  · dsimp only
    simp [hHV, hVH]
  · dsimp only
    simp [hHV, hVH]
