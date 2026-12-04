import OMAStatements.S_mo_457464

namespace OMA.P_mo_457464
open OMA.S_mo_457464

theorem solution : ∀ x y z B : ℕ, 0 < B → x*y < B →
  x*(y+B*z) % B = x*y ∧ x*(y+B*z) / B = x*z := by
  intro x y z B hB hxy
  have h : x * (y + B * z) = x * y + B * (x * z) := by ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxy,
      Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hxy, zero_add]
  exact ⟨rfl, rfl⟩

end OMA.P_mo_457464

theorem OMA.solution : type_of% @OMA.S_mo_457464.main := OMA.P_mo_457464.solution
