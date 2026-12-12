import OMAStatements.S_mse_1790674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1790674.main := by
  intro n r h
  have hu : ((ZMod.unitOfCoprime r h : (ZMod n)ˣ) : ZMod n) = (r : ZMod n) := ZMod.coe_unitOfCoprime r h
  refine ⟨fun s t => add_mul s t _, ?_⟩
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun s => s * (((ZMod.unitOfCoprime r h)⁻¹ : (ZMod n)ˣ) : ZMod n), fun s => ?_, fun s => ?_⟩
  · show s * (r : ZMod n) * (((ZMod.unitOfCoprime r h)⁻¹ : (ZMod n)ˣ) : ZMod n) = s
    rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  · show s * (((ZMod.unitOfCoprime r h)⁻¹ : (ZMod n)ˣ) : ZMod n) * (r : ZMod n) = s
    rw [← hu, mul_assoc, Units.inv_mul, mul_one]
