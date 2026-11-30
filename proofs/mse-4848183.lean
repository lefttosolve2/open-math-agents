import OMAStatements.S_mse_4848183
import Mathlib

open OMA.S_mse_4848183

theorem OMA.solution : type_of% @OMA.S_mse_4848183.main := by
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z
  · exact ⟨(0:Fin 12), 0, by decide +kernel⟩
  · exact ⟨(2:Fin 12), 0, by decide +kernel⟩
  · exact ⟨(10:Fin 12), (1/2:ℚ), by decide +kernel⟩
  · exact ⟨(0:Fin 12), (1/4:ℚ), by decide +kernel⟩
  · exact ⟨(3:Fin 12), 0, by decide +kernel⟩
  · exact ⟨(10:Fin 12), (1/4:ℚ), by decide +kernel⟩
  · exact ⟨(0:Fin 12), (1/2:ℚ), by decide +kernel⟩
  · exact ⟨(2:Fin 12), 1, by decide +kernel⟩
  · exact ⟨(10:Fin 12), 0, by decide +kernel⟩
  · exact ⟨(6:Fin 12), 1, by decide +kernel⟩
  · exact ⟨(11:Fin 12), (1/2:ℚ), by decide +kernel⟩
  · exact ⟨(8:Fin 12), 0, by decide +kernel⟩
  · exact ⟨(6:Fin 12), (1/2:ℚ), by decide +kernel⟩
  · exact ⟨(3:Fin 12), (1/2:ℚ), by decide +kernel⟩
  · exact ⟨(8:Fin 12), (1/2:ℚ), by decide +kernel⟩
  · exact ⟨(6:Fin 12), 0, by decide +kernel⟩
  · exact ⟨(1:Fin 12), (1/2:ℚ), by decide +kernel⟩
  · exact ⟨(8:Fin 12), 1, by decide +kernel⟩
  · exact ⟨(9:Fin 12), 1, by decide +kernel⟩
  · exact ⟨(4:Fin 12), 0, by decide +kernel⟩
  · exact ⟨(1:Fin 12), 1, by decide +kernel⟩
  · exact ⟨(5:Fin 12), 0, by decide +kernel⟩
  · exact ⟨(3:Fin 12), 1, by decide +kernel⟩
  · exact ⟨(5:Fin 12), 1, by decide +kernel⟩
  · exact ⟨(11:Fin 12), 1, by decide +kernel⟩
  · exact ⟨(4:Fin 12), 1, by decide +kernel⟩
  · exact ⟨(7:Fin 12), 1, by decide +kernel⟩
