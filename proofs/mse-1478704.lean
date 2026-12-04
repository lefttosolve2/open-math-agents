import OMAStatements.S_mse_1478704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1478704.main := by
  intro a h1 h2 h3 hrec n hn
  have key : ∀ m : ℕ, 1 ≤ m → a m < 2 ^ m ∧ a (m + 1) < 2 ^ (m + 1) ∧ a (m + 2) < 2 ^ (m + 2) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num [h1, h2, h3]
    | succ k hk ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      refine ⟨i1, i2, ?_⟩
      show a (k + 3) < 2 ^ (k + 3)
      have hr := hrec (k + 3) (by omega)
      rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega] at hr
      rw [hr]
      have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      have e3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
      rw [e1] at i1
      rw [e2] at i2
      rw [e3]
      omega
  exact (key n hn).1
