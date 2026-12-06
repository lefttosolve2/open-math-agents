import OMAStatements.S_arxiv_2403_10350
import Mathlib

open OMA.S_arxiv_2403_10350 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_10350.main) := by
  intro h
  let K : Set (Fin 3 → ℝ) := {x | 0 < x 0}
  have hK : IsCone K := by
    refine ⟨by simp [K], ?_⟩
    intro x hx r hr
    simp only [K, Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    positivity
  have hKK : ∀ x ∈ K, -x ∉ K := by
    intro x hx hx'
    simp only [K, Set.mem_setOf_eq, Pi.neg_apply] at hx hx'
    linarith
  obtain ⟨C, -, hC⟩ := h 3 le_rfl K K hK hK hKK
  obtain ⟨s, hs, -⟩ := hC ![2, 0, 0]
  have hmem : ∀ m : ℤ, (![1, m, 0] : Fin 3 → ℤ) ∈ s := by
    intro m
    rw [hs]
    simp [K, latticeVector]
  have hinj : Function.Injective (fun m : ℤ => (![1, m, 0] : Fin 3 → ℤ)) := by
    intro a b hab
    have := congrFun hab 1
    simpa using this
  have : (Set.univ : Set ℤ).Finite := by
    have hfin : ((fun m : ℤ => (![1, m, 0] : Fin 3 → ℤ)) ⁻¹' (s : Set (Fin 3 → ℤ))).Finite :=
      (s.finite_toSet).preimage hinj.injOn
    refine hfin.subset ?_
    intro m _
    exact hmem m
  exact Set.infinite_univ this
