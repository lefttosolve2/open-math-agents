import OMAStatements.S_mse_1471419
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1471419.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨0, k, by rw [pow_zero, one_mul]; omega⟩
    · obtain ⟨a, b, hab⟩ := ih k (by omega)
      refine ⟨a + 1, b, ?_⟩
      have hpos : 0 < 2 ^ a * (2 * b + 1) := by positivity
      have e : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by ring
      rw [e]
      omega
