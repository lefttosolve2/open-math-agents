import OMAStatements.S_mo_191932
import Mathlib

theorem OMA.W210.s1 (a b c : ℤ) : OMA.S_mo_191932.S 1 a b c = 0 := by
  unfold OMA.S_mo_191932.S; ring

theorem OMA.W210.s3 (a b c : ℤ) : OMA.S_mo_191932.S 3 a b c = 24 * (a * b * c) := by
  unfold OMA.S_mo_191932.S; ring

theorem OMA.W210.s7 (a b c : ℤ) :
    OMA.S_mo_191932.S 7 a b c = -56 * (a * b * c) * OMA.S_mo_191932.Q a b c := by
  unfold OMA.S_mo_191932.S OMA.S_mo_191932.Q; ring

theorem OMA.solution : type_of% @OMA.S_mo_191932.main := by
  refine ⟨fun a b c d e f => ⟨by rw [OMA.W210.s1, OMA.W210.s1], fun h1 h2 => ?_⟩, ?_⟩
  · rw [OMA.W210.s3, OMA.W210.s3, OMA.W210.s7, OMA.W210.s7, h1, h2]; exact ⟨rfl, rfl⟩
  · intro u hu
    simp only [OMA.W210.s1, OMA.W210.s3, OMA.W210.s7]
    simp only [OMA.S_mo_191932.table, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with h | h | h | h | h | h | h <;> subst h <;> norm_num [OMA.S_mo_191932.Q]
