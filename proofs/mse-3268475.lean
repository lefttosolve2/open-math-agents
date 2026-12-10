import OMAStatements.S_mse_3268475
import Mathlib

theorem collatz_aux : ∀ (exponents : List ℕ) (n m : ℕ),
    OMA.S_mse_3268475.follows exponents n m →
    2^exponents.sum*m = 3^exponents.length*n+OMA.S_mse_3268475.correction exponents := by
  intro exponents
  induction exponents with
  | nil =>
    intro n m h
    simp [OMA.S_mse_3268475.follows] at h
    subst h
    simp [OMA.S_mse_3268475.correction]
  | cons e es ih =>
    intro n m h
    obtain ⟨n', h1, h2⟩ := h
    have := ih n' m h2
    simp only [OMA.S_mse_3268475.correction, List.sum_cons, List.length_cons]
    calc 2 ^ (e + es.sum) * m = 2 ^ e * (2 ^ es.sum * m) := by ring
      _ = 2 ^ e * (3 ^ es.length * n' + OMA.S_mse_3268475.correction es) := by rw [this]
      _ = 3 ^ es.length * (2 ^ e * n') + 2 ^ e * OMA.S_mse_3268475.correction es := by ring
      _ = _ := by rw [h1]; ring

theorem OMA.solution : type_of% @OMA.S_mse_3268475.main := by
  intro exponents n m h
  have h1 := collatz_aux exponents n m h
  refine ⟨h1, ?_⟩
  rw [h1]
  simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, Nat.mul_mod, Nat.mod_mod]
