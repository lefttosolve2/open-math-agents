import OMAStatements.S_mo_311826
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_311826.main := by
  intro G _ _ f hmul g
  have h1 : f 1 = 0 := by
    have := hmul 1 1
    rw [mul_one] at this
    omega
  have hpow : ∀ n : ℕ, f (g ^ n) = (n : ℤ) * f g := by
    intro n
    induction n with
    | zero => simp [h1]
    | succ k ih =>
      rw [pow_succ, hmul, ih]
      push_cast; ring
  have hpos : 0 < orderOf g := orderOf_pos g
  have heq := hpow (orderOf g)
  rw [pow_orderOf_eq_one, h1] at heq
  have hne : (orderOf g : ℤ) ≠ 0 := by omega
  exact (mul_eq_zero.mp heq.symm).resolve_left hne
