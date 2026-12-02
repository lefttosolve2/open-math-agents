import OMAStatements.S_mse_513059
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_513059.main := by
  intro G _ T N hN
  exact hN.map T.toMonoidHom T.surjective
