import OMAStatements.S_arxiv_2006_08171

-- Credit: @Oceanswave

/-!
For each `1 ≤ i ≤ N`, reindexing the triangular sum `∑_{1 ≤ j ≤ i} ∑_{1 ≤ k ≤ j} a_{j,k} • z_k`
along diagonals `n = j + 1 - k` yields `∑_{1 ≤ n ≤ N} ∑_{1 ≤ k ≤ i + 1 - n} a_{n+k-1,k} • z_k`
(with summands for `n > i` empty). Applying `nnnorm_sum_le` and bounding each summand by its
supremum over `i ∈ Icc 1 N` gives the displayed inequality.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08171.main := by
  intro E _ _ a z N _
  have hdecomp : ∀ i ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k := by
    intro i hi
    have hi_le : i ≤ N := (Finset.mem_Icc.mp hi).2
    have hsub : ∑ n ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k := by
      apply Finset.sum_subset (Finset.Icc_subset_Icc_right hi_le)
      intro n hn hni
      rw [Finset.mem_Icc] at hn hni
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    rw [← hsub, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p : Σ _ : ℕ, ℕ => (⟨p.1 + 1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ))
      (fun q : Σ _ : ℕ, ℕ => (⟨q.1 + q.2 - 1, q.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
      omega
    · rintro ⟨n, k⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢
      omega
    · rintro ⟨j, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      exact Sigma.ext (by dsimp only; omega) HEq.rfl
    · rintro ⟨n, k⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      exact Sigma.ext (by dsimp only; omega) HEq.rfl
    · rintro ⟨j, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      dsimp only
      rw [show j + 1 - k + k - 1 = j by omega]
  refine ⟨hdecomp, ?_⟩
  apply Finset.sup_le
  intro i hi
  rw [hdecomp i hi]
  calc ‖∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊ :=
        nnnorm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N,
          (Finset.Icc 1 N).sup
            (fun i => ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊) :=
        Finset.sum_le_sum fun n _ =>
          Finset.le_sup
            (f := fun i => ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊) hi
