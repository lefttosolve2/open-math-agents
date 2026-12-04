import OMAStatements.S_mo_187460

namespace OMA.P_mo_187460
open OMA.S_mo_187460 
open scoped Interval

theorem solution : ∀ L C : ℝ, 0 < L →
  (0-L/2)+(L-L/2)=0 ∧
  ((0-L/2)^2+(L-L/2)^2 ≤ C * (∫ x in (0:ℝ)..L, (1:ℝ)^2) → L/2 ≤ C) := by
  intro L C hL
  refine ⟨by ring, fun h => ?_⟩
  have hint : (∫ _x in (0 : ℝ)..L, (1 : ℝ) ^ 2) = L := by simp
  rw [hint] at h
  nlinarith

end OMA.P_mo_187460

theorem OMA.solution : type_of% @OMA.S_mo_187460.main := OMA.P_mo_187460.solution
