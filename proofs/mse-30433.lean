import OMAStatements.S_mse_30433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_30433.main := by
  intro s h1 hrec
  have hb : ∀ n, 1 ≤ n → 1 ≤ s n ∧ s n ≤ 5 / 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [h1]; norm_num
    | succ k hk ih =>
      rw [hrec k hk]
      constructor <;> linarith [ih.1, ih.2]
  refine ⟨fun n hn => ?_, hb⟩
  rw [hrec n hn]
  linarith [(hb n hn).2]
