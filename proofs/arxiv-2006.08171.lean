import OMAStatements.S_arxiv_2006_08171
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08171.main := by
  intro E _ _ a z N hN
  have part1 : ∀ i ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ => (⟨x.1 + 1 - x.2, x.2⟩ : Σ _ : ℕ, ℕ))
      (fun y _ => (⟨y.1 + y.2 - 1, y.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢
      omega
    · rintro ⟨n, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢
      omega
    · rintro ⟨j, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h
      dsimp only
      rw [show j + 1 - k + k - 1 = j by omega]
    · rintro ⟨n, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h
      dsimp only
      rw [show n + k - 1 + 1 - k = n by omega]
    · rintro ⟨j, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h
      dsimp only
      rw [show j + 1 - k + k - 1 = j by omega]
  refine ⟨part1, ?_⟩
  apply Finset.sup_le
  intro i hi
  rw [part1 i hi]
  calc ‖∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊ :=
        nnnorm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun n _ =>
        Finset.le_sup (f := fun i => ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊) hi)
