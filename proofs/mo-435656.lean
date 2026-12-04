import OMAStatements.S_mo_435656
import Mathlib

open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  constructor
  · intro G _ h
    obtain ⟨c, hc⟩ := h
    have hc1 : c = 1 := by simpa using (hc 1 1).symm
    apply (commutator_eq_bot_iff G).2
    apply isMulCommutative_iff.2
    intro a b
    have hh : a * b * a⁻¹ * b⁻¹ = 1 := (hc a b).trans hc1
    simpa [mul_assoc] using congrArg (fun x => x * b * a) hh
  · norm_num
