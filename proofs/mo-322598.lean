import OMAStatements.S_mo_322598
import Mathlib

/-!
# Proof of MO 322598: Embedding a finite poset into a Boolean lattice

Taking `f x = Finset.univ.filter (fun z => z ≤ x)` (principal downsets), `f x ⊆ f y ↔ x ≤ y`
holds by reflexivity and transitivity of `≤`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_322598.main := by
  intro P _ _ _
  refine ⟨fun x => Finset.univ.filter (fun z => z ≤ x), ?_⟩
  intro x y
  simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h le_rfl, fun hxy _ hzx => hzx.trans hxy⟩
