import OMAStatements.S_mse_1137565
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1137565.main := by
  intro α A B C h x hx
  by_contra hc
  have h1 := h (Set.mem_symmDiff.mpr (Or.inl ⟨hx.1, hc⟩))
  rcases Set.mem_symmDiff.mp h1 with ⟨_, hnb⟩ | ⟨_, hna⟩
  · exact hnb hx.2
  · exact hna hx.1
