import OMAStatements.S_mo_229999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229999.main := by
  intro S _ I R A B hR hA hB hB' hAB
  have hne : A ≠ B := fun h => hB' (h ▸ hA)
  have hnot : B ∉ R.erase A := fun h => hB' (Finset.mem_of_mem_erase h)
  refine ⟨insert B (R.erase A), ?_, ?_, ?_, Finset.mem_insert_self _ _, ?_⟩
  · exact Finset.insert_subset hB ((Finset.erase_subset A R).trans hR)
  · rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hA]
    have := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  · simp [Finset.mem_insert, Finset.mem_erase, hne]
  · intro x hx
    simp only [Finset.mem_biUnion, id] at hx ⊢
    obtain ⟨C, hC, hxC⟩ := hx
    by_cases hCA : C = A
    · subst hCA
      exact ⟨B, Finset.mem_insert_self _ _, hAB hxC⟩
    · exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hCA, hC⟩), hxC⟩
