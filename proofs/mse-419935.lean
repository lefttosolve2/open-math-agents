import OMAStatements.S_mse_419935
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_419935.main := by
  have key : ∀ k : ℕ, 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
    intro k
    induction k with
    | zero => left; norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  rintro m n - - ⟨r, hr⟩
  have h8 := Nat.mod_lt r (show 8 > 0 by norm_num)
  have hs : (r * r) % 8 = ((r % 8) * (r % 8)) % 8 := Nat.mul_mod _ _ _
  generalize r % 8 = t at hs h8
  rcases key m with h1 | h1 <;> rcases key n with h2 | h2 <;> interval_cases t <;> omega
