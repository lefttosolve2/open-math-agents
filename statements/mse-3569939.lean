import Mathlib

/-!
# mℤ ∩ nℤ = lcm(m, n)ℤ, so two nontrivial subgroups of ℤ meet nontrivially

The question: for nontrivial subgroups `H₁ = mℤ`, `H₂ = nℤ` of `ℤ`, prove that `H₁ ∩ H₂ = tℤ` with `t = lcm(m, n)`, and so the intersection is nontrivial. Here `m, n ≠ 0` generate the two subgroups. `x` lies in both iff `m ∣ x` and `n ∣ x` iff `lcm(m, n) ∣ x`; `mn ≠ 0` lies in both.

Source: https://math.stackexchange.com/questions/3569939
-/

namespace OMA.S_mse_3569939

theorem main : ∀ m n : ℤ, m ≠ 0 → n ≠ 0 → AddSubgroup.zmultiples m ⊓ AddSubgroup.zmultiples n = AddSubgroup.zmultiples (lcm m n) ∧ AddSubgroup.zmultiples m ⊓ AddSubgroup.zmultiples n ≠ ⊥ := by
  sorry

end OMA.S_mse_3569939
