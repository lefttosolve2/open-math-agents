import OMAStatements.S_oeis_a065450

open OMA.S_oeis_a065450

private theorem residue_pair (n : ℕ) (hn : 4 ≤ n) :
    residue (n + 1) + residue (n + 2) = newSquares (n + 2) := by
  have h : n + 2 = (n - 3) + 5 := by omega
  have hnew : newSquares (n + 2) = 7 * (n + 2) - 3 := by
    conv_lhs => rw [h]
    rw [newSquares]
    omega
  rw [hnew]
  unfold residue
  split <;> split <;> omega

private theorem partialSum_step (n : ℕ) :
    partialSum (n + 2) =
      partialSum n + residue (n + 1) + residue (n + 2) := by
  unfold partialSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ]

theorem OMA.solution : type_of% @OMA.S_oeis_a065450.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hs : n < 6
    · interval_cases n <;> decide +kernel
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
      have hk : reachable k = partialSum k := ih k (by omega) (by omega)
      rw [reachable, partialSum_step, hk, ← residue_pair k (by omega)]
      omega