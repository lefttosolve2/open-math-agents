import OMAReductions.R_oeis_a035486_R1

-- Step oeis-a035486.R1.H1: every entry of every row of the expulsion array is
-- positive (induction on the row index: nextRow only reshuffles entries of the
-- previous row), hence the diagonal is positive on all indices.

namespace OMA.Step_a035486_H1

open OMA.S_oeis_a035486

theorem nextRow_pos (i : ℕ) {t : ℕ → ℕ} (ht : ∀ c, 1 ≤ t c) (c : ℕ) :
    1 ≤ nextRow i t c := by
  unfold nextRow
  dsimp only
  split_ifs <;> exact ht _

theorem row_pos : ∀ i c : ℕ, 1 ≤ row i c
  | 0, c => by simp [row]
  | 1, c => by simp [row]
  | i + 2, c => by
    show 1 ≤ nextRow (i + 1) (row (i + 1)) c
    exact nextRow_pos (i + 1) (row_pos (i + 1)) c

end OMA.Step_a035486_H1

theorem OMA.solution : OMA.R_oeis_a035486_R1.H1 := by
  intro i _
  exact OMA.Step_a035486_H1.row_pos i (i - 1)
