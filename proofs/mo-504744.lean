import OMAStatements.S_mo_504744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_504744.main := by
  intro x n y hx hn
  have hx2 : 2 ≤ x := by omega
  rw [← Nat.geomSum_eq hx2]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have key : (∑ i ∈ Finset.range (m + 2), x ^ i) % 4 = 3 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have : ∀ i, x ^ (i + 1 + 1) % 4 = 0 := by
      intro i
      have : x ^ (i + 1 + 1) = x ^ 2 * x ^ i := by ring
      rw [this, Nat.mul_mod, pow_two, Nat.mul_mod x x, hx]; simp
    rw [Nat.add_mod, Nat.add_mod (∑ _ ∈ _, _), Finset.sum_nat_mod]
    simp [this, pow_one, hx]
  intro h
  rw [h] at key
  have : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> [left; right] <;> ring_nf <;> omega
  omega
