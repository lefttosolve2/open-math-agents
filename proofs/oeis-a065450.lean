import OMAStatements.S_oeis_a065450

namespace OMA.S_oeis_a065450

private theorem partial_succ (n : ℕ) : partialSum (n + 1) = partialSum n + residue (n + 1) := by
  simp [partialSum, Finset.sum_range_succ]

private theorem consecutive (n : ℕ) : residue (n + 1) + residue (n + 2) = 7 * n + 11 := by
  unfold residue; split_ifs <;> omega

private theorem two_steps (n : ℕ) :
    reachable (n + 4) = partialSum (n + 4) ∧ reachable (n + 5) = partialSum (n + 5) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change reachable (n + 6) = partialSum (n + 6)
      have a : reachable (n + 6) = reachable (n + 4) + newSquares (n + 6) := rfl
      have b : partialSum (n + 6) = partialSum (n + 4) + (residue (n + 5) + residue (n + 6)) := by
        rw [show n + 6 = n + 4 + 1 + 1 from rfl, partial_succ, partial_succ, Nat.add_assoc]
      have c : newSquares (n + 6) = 7 * (n + 6) - 3 := rfl
      have d : residue (n + 5) + residue (n + 6) = 7 * (n + 4) + 11 := by
        simpa only [Nat.add_assoc] using consecutive (n + 4)
      rw [a, b, ih.1, c, d]
      omega

end OMA.S_oeis_a065450

open OMA.S_oeis_a065450

theorem OMA.solution : type_of% @OMA.S_oeis_a065450.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  exact (two_steps k).1

