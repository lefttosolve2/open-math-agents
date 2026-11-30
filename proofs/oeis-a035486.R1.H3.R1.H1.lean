import OMAReductions.R_oeis_a035486_R1_H3_R1
import Mathlib

/-!
For each n from 1 to 18 the list below records the first index i ≤ 169 at which the diagonal of
the expulsion array equals n. The values are confirmed by kernel evaluation.
-/

namespace A035486Small

def idx : List ℕ := [0, 1, 25, 2, 4, 3, 22, 6, 8, 10, 5, 32, 83, 44, 14, 7, 66, 169, 11]

theorem check : ∀ n : ℕ, n ≤ 18 → 1 ≤ n →
    1 ≤ idx.getD n 0 ∧ idx.getD n 0 ≤ 169 ∧ OMA.S_oeis_a035486.diag (idx.getD n 0) = n := by
  decide +kernel

end A035486Small

theorem OMA.solution : OMA.R_oeis_a035486_R1_H3_R1.H1 :=
  fun n h1 h18 => ⟨_, A035486Small.check n h18 h1⟩
