import OMAStatements.S_mo_229999
import Mathlib

/-!
# Proof of mo-229999

Exchanges `A` for `B` in `R` via `R' := insert B (R.erase A)` and verifies
subset containment, cardinality preservation, membership, and union coverage.
-/

open OMA.S_mo_229999

theorem OMA.solution : type_of% @OMA.S_mo_229999.main := by
  intro S _ I R A B hR hA hB hB' hAB
  refine ⟨insert B (R.erase A), ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact hB
    · exact hR (Finset.mem_of_mem_erase hX')
  · have hB_not : B ∉ R.erase A := fun h => hB' (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hB_not, Finset.card_erase_of_mem hA]
    have hpos : 0 < R.card := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  · rw [Finset.mem_insert]
    rintro (rfl | h)
    · exact hB' hA
    · exact (Finset.mem_erase.mp h).1 rfl
  · exact Finset.mem_insert_self _ _
  · intro x hx
    rw [Finset.mem_biUnion] at hx ⊢
    obtain ⟨X, hXR, hxX⟩ := hx
    by_cases hXA : X = A
    · subst hXA
      exact ⟨B, Finset.mem_insert_self _ _, hAB hxX⟩
    · exact ⟨X, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hXA, hXR⟩), hxX⟩
