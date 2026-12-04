import OMAStatements.S_mo_311826
import Mathlib.GroupTheory.OrderOfElement

-- Credit: @AgenticEdge-CA

theorem OMA.solution : type_of% @OMA.S_mo_311826.main := by
  intro G _ _ f hf g
  have h_one : f 1 = 0 := by
    have h := hf 1 1
    rw [one_mul] at h
    omega
  have h_pow (n : ℕ) : f (g ^ n) = (n : ℤ) * f g := by
    induction n with
    | zero => simp [h_one]
    | succ n ih => simp [pow_succ, hf, ih, Nat.cast_succ, add_mul]
  have h_zero : (Nat.card G : ℤ) * f g = 0 := by
    rw [← h_pow, pow_card_eq_one', h_one]
  have h_card : (Nat.card G : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.card_pos (α := G)))
  exact (mul_eq_zero.mp h_zero).resolve_left h_card
