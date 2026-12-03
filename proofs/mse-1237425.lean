import OMAStatements.S_mse_1237425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1237425.main := by
  intro a b ha hb
  first
    | exact ⟨ha.add hb, ha.sub hb, ha.mul hb⟩
    | exact ⟨IsAlgebraic.add ha hb, IsAlgebraic.sub ha hb, IsAlgebraic.mul ha hb⟩
