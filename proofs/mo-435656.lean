import OMAStatements.S_mo_435656
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  constructor
  · intro G _ ⟨c, hc⟩
    have h1 : c = 1 := by rw [← hc 1 1]; simp [commutatorElement_def]
    rw [commutator, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro a _
    rw [Subgroup.mem_centralizer_iff]
    intro b _
    have := hc b a
    rw [h1, commutatorElement_eq_one_iff_mul_comm] at this
    exact this
  · norm_num
