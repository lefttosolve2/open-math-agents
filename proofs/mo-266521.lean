import OMAStatements.S_mo_266521
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_266521.main := by
  intro G _
  refine ⟨fun a => ⟨Group.mulLeft_bijective a, Group.mulRight_bijective a⟩, Equiv.inv G, Equiv.inv G, Equiv.inv G,
    fun a b => ?_⟩
  simp [mul_inv_rev]
