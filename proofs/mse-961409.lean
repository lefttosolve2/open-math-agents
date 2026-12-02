import OMAStatements.S_mse_961409
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_961409.main := by
  intro f
  ext x
  have := RingHom.ext_rat f.toRingHom (RingEquiv.refl ℚ).toRingHom
  exact DFunLike.congr_fun this x
