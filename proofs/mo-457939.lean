import OMAStatements.S_mo_457939
import Mathlib

theorem key_aux_mo_457939 (f : ℕ → ℤ) (step : ∀ n, f (n+1) ≤ f n + 1) :
    ∀ m i, f i < 0 → 0 < f (i + m) → ∃ k, i ≤ k ∧ k ≤ i + m ∧ f k = 0 := by
  intro m
  induction m with
  | zero =>
    intro i hneg hpos
    rw [Nat.add_zero] at hpos
    omega
  | succ m ih =>
    intro i hneg hpos
    have h1 := step i
    have e : i + (m + 1) = (i + 1) + m := by omega
    rw [e] at hpos
    rcases (by omega : f (i+1) = 0 ∨ f (i+1) < 0) with h | h
    · exact ⟨i + 1, by omega, by omega, h⟩
    · obtain ⟨k, hk1, hk2, hk3⟩ := ih (i + 1) h hpos
      exact ⟨k, by omega, by omega, hk3⟩

theorem OMA.solution : type_of% @OMA.S_mo_457939.main := by
  intro f step neg pos N
  obtain ⟨i, hi, hfi⟩ := neg N
  obtain ⟨j, hj, hfj⟩ := pos i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨k, hk1, hk2, hk3⟩ := key_aux_mo_457939 f step m i hfi hfj
  exact ⟨k, by omega, hk3⟩
