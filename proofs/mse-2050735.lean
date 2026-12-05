import OMAStatements.S_mse_2050735
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2050735.main := by
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  rw [show j + 3 - 3 = j by omega, show j + 3 - 1 = j + 2 by omega]
  have aux : ∀ i : ℕ, ∃ c : ℤ, (5 : ℤ) ^ (2 ^ i) = 1 + 2 ^ (i + 2) + 2 ^ (i + 3) * c := by
    intro i
    induction i with
    | zero => exact ⟨0, by norm_num⟩
    | succ i ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + 2 ^ i * (1 + 2 * c) ^ 2, ?_⟩
      rw [pow_succ (2 : ℕ) i, pow_mul (5 : ℤ) (2 ^ i) 2, hc]
      ring
  obtain ⟨c, hc⟩ := aux j
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-c, by rw [hc]; ring⟩
