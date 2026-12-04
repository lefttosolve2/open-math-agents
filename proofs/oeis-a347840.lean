import OMAStatements.S_oeis_a347840
import Mathlib

theorem OMA.S_oeis_a347840.aux_lt : ∀ k n : ℕ, 1 ≤ n → OMA.S_oeis_a347840.aAux k n < 2 * n := by
  intro k
  induction k with
  | zero => intro n hn; simp [OMA.S_oeis_a347840.aAux]; omega
  | succ k ih =>
    intro n hn
    simp only [OMA.S_oeis_a347840.aAux]
    split_ifs with h
    · have := ih ((n + 1) / 4) (by omega)
      omega
    · omega

theorem OMA.solution : type_of% @OMA.S_oeis_a347840.main := by
  intro n hn
  exact OMA.S_oeis_a347840.aux_lt n n hn
