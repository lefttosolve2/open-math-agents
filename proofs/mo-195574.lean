import OMAStatements.S_mo_195574
import Mathlib

namespace OMA.Aux195574

theorem odd_num_den (S : Finset ℕ) (h2 : 2 ∉ S) (x : ℚ)
    (hx : OMA.S_mo_195574.IsSUnit S x) : Odd x.num ∧ Odd (x.den : ℤ) := by
  have hn : ¬ 2 ∣ x.num.natAbs := fun h => h2 (hx.2 2 Nat.prime_two (Or.inl h))
  have hd : ¬ 2 ∣ x.den := fun h => h2 (hx.2 2 Nat.prime_two (Or.inr h))
  constructor
  · rw [← Int.natAbs_odd, Nat.odd_iff]
    omega
  · have h : Odd x.den := by
      rw [Nat.odd_iff]
      omega
    exact h.natCast

theorem part1 : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 2 ∉ S →
    ∀ x y : ℚ, OMA.S_mo_195574.IsSUnit S x → OMA.S_mo_195574.IsSUnit S y → x + y ≠ 1 := by
  intro S _ h2 x y hx hy hxy
  obtain ⟨hxn, hxd⟩ := odd_num_den S h2 x hx
  obtain ⟨hyn, hyd⟩ := odd_num_den S h2 y hy
  have hxd0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hyd0 : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  rw [← Rat.num_div_den x, ← Rat.num_div_den y, div_add_div _ _ hxd0 hyd0,
    div_eq_one_iff_eq (mul_ne_zero hxd0 hyd0)] at hxy
  have key : x.num * (y.den : ℤ) + (x.den : ℤ) * y.num = (x.den : ℤ) * (y.den : ℤ) := by
    exact_mod_cast hxy
  have he : Even (x.num * (y.den : ℤ) + (x.den : ℤ) * y.num) := (hxn.mul hyd).add_odd (hxd.mul hyn)
  rw [key] at he
  exact (Int.not_even_iff_odd.mpr (hxd.mul hyd)) he

theorem part2 : ∀ (s : ℕ) (p : ℝ), 3 ≤ p → p ≤ 2 ^ (s + 1) →
    3 ^ s * (p - 2 + (p - 1) / Real.log p) * 2 ^ (4 ^ s + 1) ≤ 8 * 6 ^ s * 2 ^ (4 ^ s) := by
  intro s p hp3 hp2
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog : 1 < Real.log p := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith
  have h1 : (p - 1) / Real.log p ≤ p - 1 := div_le_self (by linarith) hlog.le
  have h6 : (6 : ℝ) ^ s = 3 ^ s * 2 ^ s := by
    rw [← mul_pow]
    norm_num
  have h2 : (2 : ℝ) ^ (4 ^ s + 1) = 2 ^ (4 ^ s) * 2 := pow_succ _ _
  have hp2' : p ≤ 2 * 2 ^ s := by
    rw [pow_succ] at hp2
    linarith
  have key : p - 2 + (p - 1) / Real.log p ≤ 4 * 2 ^ s := by linarith
  have h3 : (0 : ℝ) ≤ 3 ^ s * 2 ^ (4 ^ s) * 2 := by positivity
  rw [h6, h2]
  calc 3 ^ s * (p - 2 + (p - 1) / Real.log p) * (2 ^ (4 ^ s) * 2)
      = (3 ^ s * 2 ^ (4 ^ s) * 2) * (p - 2 + (p - 1) / Real.log p) := by ring
    _ ≤ (3 ^ s * 2 ^ (4 ^ s) * 2) * (4 * 2 ^ s) := mul_le_mul_of_nonneg_left key h3
    _ = 8 * (3 ^ s * 2 ^ s) * 2 ^ (4 ^ s) := by ring

end OMA.Aux195574

theorem OMA.solution : type_of% @OMA.S_mo_195574.main :=
  ⟨OMA.Aux195574.part1, OMA.Aux195574.part2⟩
