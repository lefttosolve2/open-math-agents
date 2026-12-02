import OMAStatements.S_mse_1434556
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1434556.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : 2 * (m + 1) = 2 * m + 2 := by ring
  have e2 : m + 1 - 1 = m := by omega
  rw [e2, e1]
  show 2 * ((2 * m + 2).choose (m + 1) + (2 * m + 2).choose m) = (2 * m + 4).choose (m + 2)
  have h1 : (2 * m + 4).choose (m + 2) = (2 * m + 3).choose (m + 1) + (2 * m + 3).choose (m + 2) :=
    Nat.choose_succ_succ (2 * m + 3) (m + 1)
  have h2 : (2 * m + 3).choose (m + 1) = (2 * m + 2).choose m + (2 * m + 2).choose (m + 1) :=
    Nat.choose_succ_succ (2 * m + 2) m
  have h3 : (2 * m + 3).choose (m + 2) = (2 * m + 2).choose (m + 1) + (2 * m + 2).choose (m + 2) :=
    Nat.choose_succ_succ (2 * m + 2) (m + 1)
  have h4 : (2 * m + 2).choose (m + 2) = (2 * m + 2).choose m := by
    have := Nat.choose_symm (n := 2 * m + 2) (k := m) (by omega)
    rw [show 2 * m + 2 - m = m + 2 by omega] at this
    exact this
  omega
