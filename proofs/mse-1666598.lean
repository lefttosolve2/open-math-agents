import OMAStatements.S_mse_1666598
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1666598.main := by
  intro L h0 h1 hrec
  have L2 : L 2 = 3 := by
    have := hrec 0
    simp only [zero_add] at this
    rw [this, h1, h0]
    norm_num
  have L3 : L 3 = 4 := by
    have h := hrec 1
    have e : L 3 = L 2 + L 1 := h
    rw [e, L2, h1]
    norm_num
  have key : ∀ n, 5 * (Nat.fib (n + 1) : ℤ) = L n + L (n + 2) ∧ 5 * (Nat.fib (n + 2) : ℤ) = L (n + 1) + L (n + 3) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · show 5 * (Nat.fib 1 : ℤ) = L 0 + L 2
        rw [h0, L2]
        norm_num
      · show 5 * (Nat.fib 2 : ℤ) = L 1 + L 3
        rw [h1, L3]
        norm_num
    | succ n ih =>
      obtain ⟨hA, hB⟩ := ih
      refine ⟨hB, ?_⟩
      show 5 * (Nat.fib (n + 3) : ℤ) = L (n + 2) + L (n + 4)
      have f : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
      have r0 : L (n + 2) = L (n + 1) + L n := hrec n
      have r1 : L (n + 4) = L (n + 3) + L (n + 2) := hrec (n + 2)
      rw [f]
      push_cast
      linarith
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega]
  exact (key k).1
