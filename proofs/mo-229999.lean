import OMAStatements.S_mo_229999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229999.main := by
  intro S _ I R A B hR hA hB hBnot hAB
  classical
  let R' : Finset (Finset S) := insert B (R.erase A)
  have hBnotErase : B ∉ R.erase A := by
    intro h
    exact hBnot (Finset.mem_erase.mp h).2
  have hneq : A ≠ B := by
    intro h
    exact hBnot (h ▸ hA)
  refine ⟨R', ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hc
    · exact hB
    · exact hR (Finset.mem_erase.mp hc).2
  · rw [show R' = insert B (R.erase A) by rfl]
    rw [Finset.card_insert_of_notMem hBnotErase, Finset.card_erase_of_mem hA]
    have hpos : 0 < R.card := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  · simp [R', hneq]
  · simp [R']
  · intro z hz
    obtain ⟨C, hCR, hzC⟩ := Finset.mem_biUnion.mp hz
    apply Finset.mem_biUnion.mpr
    by_cases hCA : C = A
    · refine ⟨B, Finset.mem_insert_self _ _, ?_⟩
      exact hAB (hCA ▸ hzC)
    · refine ⟨C, Finset.mem_insert_of_mem ?_, hzC⟩
      exact Finset.mem_erase.mpr ⟨hCA, hCR⟩
