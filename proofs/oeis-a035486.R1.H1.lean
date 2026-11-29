import OMAReductions.R_oeis_a035486_R1
import Mathlib

-- Step oeis-a035486.R1.H1: hypothesis H1 of reduction oeis-a035486.R1
-- Credit: @ehsanmok

namespace OMA.Step_a035486
open OMA.S_oeis_a035486

theorem nextRow_pos (i : ℕ) (t : ℕ → ℕ) (h : ∀ c, 1 ≤ t c) (c : ℕ) : 1 ≤ nextRow i t c := by
  unfold nextRow
  dsimp only
  split_ifs <;> exact h _

theorem row_pos : ∀ i c, 1 ≤ row i c
  | 0, c => by simp [row]
  | 1, c => by simp [row]
  | i + 2, c => by
    show 1 ≤ nextRow (i + 1) (row (i + 1)) c
    exact nextRow_pos _ _ (row_pos (i + 1)) c

theorem H1 : Set.MapsTo diag {i : ℕ | 1 ≤ i} {n : ℕ | 1 ≤ n} := by
  intro i _
  exact row_pos i (i - 1)

end OMA.Step_a035486

theorem OMA.solution : OMA.R_oeis_a035486_R1.H1 := OMA.Step_a035486.H1
