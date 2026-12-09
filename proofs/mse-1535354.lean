import OMAStatements.S_mse_1535354
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1535354.main := by
  have key : ∀ n : ℕ, ∃ s : Finset ℕ, (∀ x ∈ s, (x.Prime ∨ x = 1) ∧ x ≤ n) ∧ ∑ x ∈ s, x = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.lt_or_ge n 2 with hn | hn
      · interval_cases n
        · exact ⟨∅, by simp, by simp⟩
        · exact ⟨{1}, by simp, by simp⟩
      · obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
        obtain ⟨s, hs, hsum⟩ := ih (n - p) (by omega)
        have hnot : p ∉ s := by
          intro h
          have := (hs p h).2
          omega
        refine ⟨insert p s, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact ⟨Or.inl hp, by omega⟩
          · exact ⟨(hs x hx).1, by have := (hs x hx).2; omega⟩
        · rw [Finset.sum_insert hnot, hsum]
          omega
  intro n
  obtain ⟨s, hs, hsum⟩ := key n
  exact ⟨s, fun x hx => (hs x hx).1, hsum⟩
