import OMAStatements.S_mo_290056
import Mathlib

/-!
The Knaster-Tarski theorem of Mathlib: `OrderHom.map_lfp` and `OrderHom.lfp_le`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_290056.main :=
  fun _ _ f => ⟨f.map_lfp, fun _ ha => f.lfp_le ha.le⟩
