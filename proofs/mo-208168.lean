import OMAStatements.S_mo_208168
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_208168.main := by
  intro n L h hh
  refine ⟨fun q => if q.val = 0 then id else fun _ => 0,
    fun q p => if q.val = 0 then h p else fun _ => 0, ?_, ?_, ?_⟩
  · intro q; dsimp only
    split_ifs
    · exact LipschitzWith.id
    · exact (LipschitzWith.const 0).weaken zero_le'
  · intro q p; dsimp only
    split_ifs
    · exact hh p
    · exact (LipschitzWith.const 0).weaken zero_le'
  · intro x
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro q _ hq
      have hne : q.val ≠ 0 := fun h0 => hq (Fin.ext h0)
      simp [hne]
    · intro h0; exact absurd (Finset.mem_univ _) h0
