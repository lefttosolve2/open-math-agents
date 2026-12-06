import OMAStatements.S_mse_2202966
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2202966.main := by
  refine ⟨Int.castRingHom (ZMod 4), ZMod.intCast_surjective, inferInstance, ?_⟩
  intro h
  have h2 : (2 : ZMod 4) * 2 = 0 := by decide
  have h3 := mul_self_eq_zero.mp h2
  exact absurd h3 (by decide)
