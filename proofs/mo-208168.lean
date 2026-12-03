import OMAStatements.S_mo_208168
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208168.main := by
  intro n L h hL
  refine ⟨fun _ => id, fun q p => if q = 0 then h p else fun _ => 0, ?_, ?_, ?_⟩
  · intro q
    exact LipschitzWith.id
  · intro q p
    show LipschitzWith L (if q = 0 then h p else fun _ => 0)
    split_ifs with hq
    · exact hL p
    · exact LipschitzWith.const' (α := ℝ) (0 : ℝ)
  · intro x
    simp only [id]
    rw [Finset.sum_eq_single (0 : Fin (2 * n + 1))]
    · simp
    · intro q _ hq
      simp [hq]
    · intro h0
      exact absurd (Finset.mem_univ _) h0
