import OMAStatements.S_mo_311826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_311826.main := by
  intro G _ _ f hf g
  have h1 : f 1 = 0 := by
    have h := hf 1 1
    rw [mul_one] at h
    linarith
  have hp : ∀ n : ℕ, f (g ^ n) = n * f g := by
    intro n
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [pow_succ, hf, ih]
      push_cast
      ring
  have h2 := hp (orderOf g)
  rw [pow_orderOf_eq_one, h1] at h2
  have hpos : 0 < orderOf g := orderOf_pos g
  have hne : (orderOf g : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  exact (mul_eq_zero.mp h2.symm).resolve_left hne
