import OMAStatements.S_arxiv_2403_10350

-- Disproof against a statement another account has sent (pull request 125883); not merged yet.
-- Counterexample: d = 3 and K = L = the open half-space x 0 > 0, which is a cone in the statement's
-- sense; for n = (2, 0, 0) every k = (1, j, 0) lies in the set, so no finite set represents it.

open OMA.S_arxiv_2403_10350

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_10350.main) := by
  intro h
  let K : Set (Fin 3 → ℝ) := {x | 0 < x 0}
  have hK : IsCone K := by
    refine ⟨by simp [K], fun x hx r hr => ?_⟩
    simp only [K, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    exact mul_pos hr hx
  have hKL : ∀ x ∈ K, -x ∉ K := by
    intro x hx hnx
    simp only [K, Set.mem_ofPred_eq, Pi.neg_apply] at hx hnx
    linarith
  obtain ⟨C, _, hC⟩ := h 3 le_rfl K K hK hK hKL
  obtain ⟨s, hs⟩ := hC ![2, 0, 0]
  let f : ℕ → Fin 3 → ℤ := fun j => ![1, (j : ℤ), 0]
  have hf : Function.Injective f := by
    intro a b hab
    have := congrFun hab 1
    simpa [f] using this
  have hmem : ∀ j, f j ∈ s := by
    intro j
    rw [hs.1]
    simp [f, K, latticeVector]
  have hsub : Set.range f ⊆ (s : Set (Fin 3 → ℤ)) := by
    rintro _ ⟨j, rfl⟩
    exact hmem j
  exact (Set.infinite_range_of_injective hf) (s.finite_toSet.subset hsub)
