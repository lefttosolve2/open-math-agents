import OMAStatements.S_mse_1854540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1854540.main := by
  intro a b ha hb
  obtain ⟨g, a', b', hg, hcop, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have h1 : Nat.Coprime (a' + b') a' := by
    rw [add_comm]
    exact Nat.coprime_add_self_left.mpr hcop.symm
  have h2 : Nat.Coprime (a' + b') b' := Nat.coprime_add_self_left.mpr hcop
  have h3 : Nat.Coprime (a' + b') (a' * b') := Nat.Coprime.mul_right h1 h2
  rw [Nat.lcm_mul_right, Nat.Coprime.lcm_eq_mul hcop, ← add_mul, Nat.gcd_mul_right, Nat.gcd_mul_right, h3, hcop]
