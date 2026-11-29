import OMAStatements.S_mo_485162
import Mathlib

open OMA.S_mo_485162

lemma Bs (n : ℕ) : B (n + 1) = B n * (2 * (2 * n + 1)) / (n + 1) := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((n : ℚ) + 1) * B (n + 1) = 2 * (2 * n + 1) * B n := by
    unfold B; exact_mod_cast h
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  linarith

lemma Bpos (n : ℕ) : 0 < B n := by
  unfold B; exact_mod_cast Nat.choose_pos (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_485162.main := by
  refine ⟨fun n => ?_, fun n k => ?_⟩
  · rw [Bs n, show 2 * n + 1 = (2 * n) + 1 from rfl, Bs (2 * n)]
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    have hm : ((2 * n : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  · rw [Bs n, Bs (n + k)]
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    have hm : ((n + k : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    push_cast
    ring
