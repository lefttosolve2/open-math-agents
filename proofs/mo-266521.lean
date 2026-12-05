import OMAStatements.S_mo_266521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266521.main := by
  intro G _
  refine ⟨fun a => ⟨⟨fun b c h => mul_left_cancel h, fun b => ⟨a⁻¹ * b, by simp⟩⟩,
    ⟨fun b c h => mul_right_cancel h, fun b => ⟨b * a⁻¹, by simp⟩⟩⟩, ?_⟩
  refine ⟨Equiv.inv G, Equiv.inv G, Equiv.inv G, fun a b => ?_⟩
  simp [mul_inv_rev]
