import OMAStatements.S_mse_190518
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_190518.main := by
  intro S h2 hp
  have key : ∀ d m : ℕ, m + d ∈ S → m ∈ S := by
    intro d
    induction d with
    | zero => intro m hm; simpa using hm
    | succ d ih => intro m hm; exact ih m (hp _ (by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hm))
  ext n
  simp only [Set.mem_univ, iff_true]
  have hn : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
  exact key (2 ^ n - n) n (by rw [Nat.add_sub_cancel' hn]; exact h2 n)
