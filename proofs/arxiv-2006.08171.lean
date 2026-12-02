import OMAStatements.S_arxiv_2006_08171

open OMA.S_arxiv_2006_08171 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08171.main := by
  intro E _ _ a z N hN
  have part1 : ∀ i ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => (⟨p.1 + 1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ))
      (fun p _ => (⟨p.1 + p.2 - 1, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
      omega
    · rintro ⟨n, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
      omega
    · rintro ⟨j, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      dsimp only
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      omega
    · rintro ⟨n, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      dsimp only
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      omega
    · rintro ⟨j, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      show a j k • z k = a (j + 1 - k + k - 1) k • z k
      rw [show j + 1 - k + k - 1 = j by omega]
  refine ⟨part1, ?_⟩
  apply Finset.sup_le
  intro i hi
  rw [part1 i hi]
  refine (nnnorm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
  exact Finset.le_sup (f := fun i => ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊) hi
