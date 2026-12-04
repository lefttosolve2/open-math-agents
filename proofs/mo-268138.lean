import OMAStatements.S_mo_268138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_268138.main := by
  intro a h0 hrec
  have h1 : ∀ n, a n = (Nat.centralBinom n : ℚ) := by
    intro n
    induction n with
    | zero => rw [h0, Nat.centralBinom_zero]; norm_num
    | succ n ih =>
      have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.succ_mul_centralBinom_succ n)
      push_cast at h
      have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
      rw [hrec n, ih, div_mul_eq_mul_div, div_eq_iff hpos]
      linarith [h]
  refine ⟨h1, fun n => ⟨(Nat.centralBinom n : ℤ), ?_⟩⟩
  rw [h1 n]
  push_cast
  rfl
