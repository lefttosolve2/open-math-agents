import OMAStatements.S_mse_3441775
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3441775.main := by
  intro h h0 he ho n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp [h0]
      · rw [he k hk]
        have := ih k (by omega)
        omega
    · rw [ho k]
      have := ih k (by omega)
      omega
