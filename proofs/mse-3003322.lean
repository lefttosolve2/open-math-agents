import OMAStatements.S_mse_3003322
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3003322.main := by
  intro ι s x
  classical
  have hs : ∀ m : ℕ, (m + 1).choose 2 = m.choose 2 + m := by
    intro m
    have h := Nat.choose_succ_succ' m 1
    rw [Nat.choose_one_right] at h
    rw [add_comm (m.choose 2) m]
    exact h
  have two : ∀ a b : ℕ, a.choose 2 + b.choose 2 ≤ (a + b).choose 2 := by
    intro a b
    induction b with
    | zero =>
      rw [Nat.choose_eq_zero_of_lt (by norm_num : (0 : ℕ) < 2)]
      simp
    | succ n ih =>
      rw [← add_assoc, hs, hs]
      omega
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sum_insert hi]
  exact le_trans (Nat.add_le_add_left ih _) (two _ _)
