import OMAStatements.S_mo_504744
import Mathlib

/-! For `x ≡ 2 (mod 4)` and `n ≥ 2`, `(x^n - 1)/(x - 1) = 1 + x + x^2 (⋯) ≡ 3 (mod 4)`,
while squares are `0` or `1` mod `4`. -/

theorem OMA.solution : type_of% @OMA.S_mo_504744.main := by
  intro x n y hx hn
  have hx2 : 2 ≤ x := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hgeom : (x ^ (m + 2) - 1) / (x - 1) = ∑ i ∈ Finset.range (m + 2), x ^ i :=
    (Nat.geomSum_eq hx2 _).symm
  have hsplit : ∑ i ∈ Finset.range (m + 2), x ^ i = 1 + x + x ^ 2 * ∑ i ∈ Finset.range m, x ^ i := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum,
      Finset.sum_congr rfl (fun i _ => (by ring : x ^ (i + 1 + 1) = x ^ 2 * x ^ i))]
    ring
  have hx4 : x ^ 2 % 4 = 0 := by
    rw [Nat.pow_mod, hx]
  have hmod : (∑ i ∈ Finset.range (m + 2), x ^ i) % 4 = 3 := by
    rw [hsplit, Nat.add_mod, Nat.mul_mod, hx4, zero_mul, Nat.zero_mod, add_zero, Nat.add_mod, hx]
  rw [hgeom]
  intro h
  rw [h] at hmod
  have : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have : y % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases (y % 4) <;> simp
  omega
