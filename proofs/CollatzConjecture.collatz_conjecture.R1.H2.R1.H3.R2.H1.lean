import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2

-- Adapted from the accepted Collatz orbit proof by @xlh1551 and @conormcfarland.
open CollatzConjecture

private def search (b : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < b)
  | k + 1, x => decide (x < b) || search b k (collatzStep x)

private lemma sound (b : ℕ) : ∀ k x, search b k x = true → ∃ i, collatzStep^[i] x < b
  | 0, _, h => ⟨0, of_decide_eq_true h⟩
  | k + 1, x, h => by
    simp only [search, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨i, hi⟩ := sound b k (collatzStep x) h
      exact ⟨i + 1, hi⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2.H1 := by
  intro n hlo hhi _
  have cert : (List.range' 1000 9000).all (fun n => search n 132 n) = true := by
    decide +kernel
  exact sound _ _ _ (List.all_eq_true.mp cert n (List.mem_range'_1.mpr (by omega)))
