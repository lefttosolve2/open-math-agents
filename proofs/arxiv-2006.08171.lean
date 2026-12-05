import OMAStatements.S_arxiv_2006_08171
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08171.main := by
  intro E _ _ a z N hN
  have part1 : ∀ i ∈ Finset.Icc 1 N,
      (∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k) =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.1 + 1 - p.2, p.2⟩) (fun p _ => ⟨p.1 + p.2 - 1, p.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢
      omega
    · rintro ⟨n, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢
      omega
    · rintro ⟨j, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      omega
    · rintro ⟨n, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      omega
    · rintro ⟨j, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h
      have e : j + 1 - k + k - 1 = j := by omega
      simp only [e]
  refine ⟨part1, ?_⟩
  apply Finset.sup_le
  intro i hi
  rw [part1 i hi]
  refine (nnnorm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro n hn
  exact Finset.le_sup (f := fun i => ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊) hi
