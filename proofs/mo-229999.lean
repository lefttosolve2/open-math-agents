import OMAStatements.S_mo_229999
import Mathlib

-- Replace A by B: R' = insert B (R.erase A). It has the same size (B is not in R), lies in I,
-- avoids A (A is in R while B is not, so A is not B), contains B, and covers the union since
-- A is contained in B.

theorem OMA.solution : type_of% @OMA.S_mo_229999.main := by
  intro S _ I R A B hR hA hB hB' hAB
  have hAneB : A ≠ B := by
    rintro rfl; exact hB' hA
  refine ⟨insert B (R.erase A), ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX
    · exact hB
    · exact hR (Finset.mem_of_mem_erase hX)
  · rw [Finset.card_insert_of_notMem (fun h => hB' (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hA]
    have : 0 < R.card := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hAneB h
    · exact (Finset.notMem_erase A R) h
  · exact Finset.mem_insert_self _ _
  · intro x hx
    rw [Finset.mem_biUnion] at hx ⊢
    obtain ⟨X, hX, hx⟩ := hx
    by_cases hXA : X = A
    · subst hXA
      exact ⟨B, Finset.mem_insert_self _ _, hAB hx⟩
    · exact ⟨X, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hXA, hX⟩), hx⟩
