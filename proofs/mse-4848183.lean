import OMAStatements.S_mse_4848183
import Mathlib
open OMA.S_mse_4848183
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : type_of% @OMA.S_mse_4848183.main := by
  intro x y z
  fin_cases x
  · fin_cases y
    · fin_cases z
      · exact ⟨(0 : Fin 12), (0 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(2 : Fin 12), (0 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(10 : Fin 12), (1/2 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
    · fin_cases z
      · exact ⟨(0 : Fin 12), (1/4 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(2 : Fin 12), (1/2 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(10 : Fin 12), (1/4 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
    · fin_cases z
      · exact ⟨(0 : Fin 12), (1/2 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(2 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(10 : Fin 12), (0 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
  · fin_cases y
    · fin_cases z
      · exact ⟨(6 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(11 : Fin 12), (1/2 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(8 : Fin 12), (0 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
    · fin_cases z
      · exact ⟨(6 : Fin 12), (1/2 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(3 : Fin 12), (1/2 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(8 : Fin 12), (1/2 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
    · fin_cases z
      · exact ⟨(6 : Fin 12), (0 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(1 : Fin 12), (1/2 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(8 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
  · fin_cases y
    · fin_cases z
      · exact ⟨(9 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(4 : Fin 12), (0 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(1 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
    · fin_cases z
      · exact ⟨(5 : Fin 12), (0 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(3 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(5 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
    · fin_cases z
      · exact ⟨(11 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(4 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
      · exact ⟨(7 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by dsimp [pointOn, ends]; norm_num⟩
