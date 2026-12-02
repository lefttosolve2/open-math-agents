import OMAStatements.S_arxiv_2403_10350
import Mathlib

namespace OMA.S_arxiv_2403_10350

private def upperCone : Set (Fin 3 → ℝ) := {x | 0 < x 0}

private lemma isCone_upperCone : IsCone upperCone := by
  refine ⟨?_, ?_⟩
  · simp [upperCone]
  · intro x hx r hr
    simp only [upperCone, Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    exact mul_pos hr hx

private lemma disjoint_neg_upperCone : ∀ x ∈ upperCone, -x ∉ upperCone := by
  intro x hx hnx
  simp only [upperCone, Set.mem_setOf_eq, Pi.neg_apply] at hx hnx
  linarith

private lemma disproof_aux : ¬ (type_of% @OMA.S_arxiv_2403_10350.main) := by
  intro h
  obtain ⟨C, _, hC⟩ :=
    h 3 (le_refl 3) upperCone upperCone isCone_upperCone isCone_upperCone disjoint_neg_upperCone
  let n : Fin 3 → ℤ := fun i => if i = 0 then 2 else 0
  obtain ⟨s, hs, _⟩ := hC n
  let f : ℤ → (Fin 3 → ℤ) := fun m i => if i = 0 then 1 else m
  have hf_inj : Function.Injective f := by
    intro a b hab
    have := congr_fun hab 1
    simpa [f] using this
  have hf_mem : ∀ m : ℤ, f m ∈ s := by
    intro m
    rw [hs]
    simp [upperCone, latticeVector, n, f]
  have hinf : Set.Infinite (s : Set (Fin 3 → ℤ)) :=
    Set.infinite_of_injective_forall_mem hf_inj hf_mem
  exact hinf s.finite_toSet

end OMA.S_arxiv_2403_10350

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_10350.main) :=
  OMA.S_arxiv_2403_10350.disproof_aux
