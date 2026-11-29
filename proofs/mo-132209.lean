import OMAStatements.S_mo_132209
import Mathlib

open Set Filter
open scoped Topology Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_132209.main := by
  let τ : TopologicalSpace (Set ℝ) :=
    { IsOpen := fun s => s = ∅ ∨ s = Set.univ
      isOpen_univ := Or.inr rfl
      isOpen_inter := fun s t hs ht => by
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
      isOpen_sUnion := fun S hS => by
        by_cases h : Set.univ ∈ S
        · right
          exact Set.Subset.antisymm (Set.subset_univ _) (Set.subset_sUnion_of_mem h)
        · left
          ext x
          simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro t ht
          rcases hS t ht with rfl | rfl
          · exact Set.notMem_empty x
          · exact (h ht).elim }
  refine ⟨Set ℝ, τ, ?_, ?_, ?_⟩
  · intro U hU hcov
    refine ⟨{∅}, Set.countable_singleton _, ?_⟩
    intro x
    have hx : x ∈ ⋃₀ U := hcov.symm ▸ Set.mem_univ x
    rcases Set.mem_sUnion.mp hx with ⟨V, hVU, hxV⟩
    rcases hU V hVU with rfl | rfl
    · exact (Set.notMem_empty x hxV).elim
    · exact ⟨Set.univ, hVU, Set.mem_univ x, ⟨∅, Set.mem_singleton _, Set.mem_univ _⟩⟩
  · refine ⟨fun _ _ => Set.univ, ?_, ?_⟩
    · intro n x
      exact ⟨Or.inr rfl, Set.mem_univ x, subset_rfl⟩
    · intro x s _
      letI : TopologicalSpace (Set ℝ) := τ
      rw [tendsto_nhds]
      intro u hu hxu
      rcases hu with rfl | rfl
      · exact (Set.notMem_empty x hxu).elim
      · exact Filter.Eventually.of_forall (fun _ => Set.mem_univ _)
  · rw [Cardinal.mk_set, Cardinal.mk_real]
    exact Cardinal.cantor 𝔠
