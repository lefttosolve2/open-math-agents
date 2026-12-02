import OMAStatements.S_mo_467195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467195.main := by
  intro c x u hc0 hc1 hx0 hx1 hu0 hle hgt
  have key : ∀ n : ℕ, 0 < u n ∧ u n ≤ 1 ∧ ∃ m : ℤ, u n = x - n * c + m := by
    intro n
    induction n with
    | zero =>
      refine ⟨by rw [hu0]; exact hx0, by rw [hu0]; exact hx1, 0, ?_⟩
      simp [hu0]
    | succ n ih =>
      obtain ⟨h0, h1, m, hm⟩ := ih
      by_cases h : u n ≤ c
      · have e := hle n h
        refine ⟨by linarith, by linarith, m + 1, ?_⟩
        rw [e, hm]
        push_cast
        ring
      · have h' : c < u n := lt_of_not_ge h
        have e := hgt n h'
        refine ⟨by linarith, by linarith, m, ?_⟩
        rw [e, hm]
        push_cast
        ring
  intro n
  obtain ⟨h0, h1, m, hm⟩ := key n
  have hceil : ⌈x - n * c⌉ = 1 - m := by
    rw [Int.ceil_eq_iff]
    constructor
    · push_cast
      linarith
    · push_cast
      linarith
  rw [hceil, hm]
  push_cast
  ring
