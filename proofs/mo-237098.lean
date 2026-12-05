import OMAStatements.S_mo_237098

namespace OMA.P_mo_237098

open OMA.S_mo_237098

theorem solution : type_of% @OMA.S_mo_237098.main := by
  have hstrict : StrictMono ratio := by
    intro a b hab
    have hab' : (a : ℚ) < (b : ℚ) := Nat.cast_lt.mpr hab
    dsimp only [ratio]
    have ha : (0 : ℚ) < 2 * ((a : ℚ) + 3) := by positivity
    have hb : (0 : ℚ) < 2 * ((b : ℚ) + 3) := by positivity
    rw [div_lt_div_iff₀ ha hb]
    have hdiff :
        (((b : ℚ) + 3) ^ 2 - 1) * (2 * ((a : ℚ) + 3)) -
          (((a : ℚ) + 3) ^ 2 - 1) * (2 * ((b : ℚ) + 3)) =
        2 * ((b : ℚ) - (a : ℚ)) * (((a : ℚ) + 3) * ((b : ℚ) + 3) + 1) := by ring
    have hpos : 0 < 2 * ((b : ℚ) - (a : ℚ)) * (((a : ℚ) + 3) * ((b : ℚ) + 3) + 1) := by
      have hba : 0 < (b : ℚ) - (a : ℚ) := by linarith
      positivity
    linarith
  refine ⟨fun t => by ring, fun n => ?_, hstrict, Set.infinite_range_of_injective hstrict.injective⟩
  dsimp only [ratio]
  have hden : (0 : ℚ) < 2 * ((n : ℚ) + 3) := by positivity
  rw [one_lt_div hden]
  have hn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  nlinarith

end OMA.P_mo_237098

theorem OMA.solution : type_of% @OMA.S_mo_237098.main :=
  OMA.P_mo_237098.solution
