import OMAStatements.S_mse_771006
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_771006.main := by
  have h : ∀ n : ℕ, 4 ≤ n → (∑ k ∈ Finset.Icc 1 n, Nat.factorial k) % 5 = 3 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.add_mod, ih]
      obtain ⟨c, hc⟩ : 5 ∣ Nat.factorial (m + 1) := Nat.dvd_factorial (by norm_num) (by omega)
      simp [hc]
  rintro n hn ⟨m, hm⟩
  have h1 := h n hn
  rw [hm, Nat.pow_mod] at h1
  rcases (by omega : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4) with r | r | r | r | r <;> rw [r] at h1 <;> norm_num at h1
