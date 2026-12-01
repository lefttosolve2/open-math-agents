import OMAStatements.S_mo_143308
import Mathlib

-- Problem: the explicit solution ((2-m)/2, 1, ..., 1; w = 1) of the source's system (MathOverflow
-- 143308)
-- Upstream: formal-conjectures statements/mo-143308.lean (declaration OMA.S_mo_143308.main)
-- Every index other than 0 has value 1. In the convolution sum for k the index 0 occurs exactly
-- at j = 0 and at j = 2k (2 ≤ 2k ≤ m - 2), so the sum is (m - 2) + 2 (2 - m)/2 = 0. The other
-- equations only involve nonzero indices.

namespace OMA.P143308

theorem mod_zero_iff {m a j : ℕ} (hj : j < m) (ha : a < m) :
    (a + m - j) % m = 0 ↔ j = a := by
  rcases Nat.lt_or_ge a j with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show a + m - j = (a - j) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

end OMA.P143308

open OMA.P143308 OMA.S_mo_143308 in
theorem OMA.solution : type_of% @OMA.S_mo_143308.main := by
  intro m hm hev
  obtain ⟨r, rfl⟩ := hev
  have hr : (r + r) / 2 = r := by omega
  set x : ℕ → ℂ := fun i => if i = 0 then (2 - ((r + r : ℕ) : ℂ)) / 2 else 1 with hx
  have hx1 : ∀ i, i ≠ 0 → x i = 1 := fun i hi => by simp [hx, hi]
  unfold IsSolution
  rw [hr]
  refine ⟨?_, ?_, ?_, ?_, by simp⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hsum : ∀ j ∈ Finset.range (r + r), x j * x ((2 * k + (r + r) - j) % (r + r)) =
        1 + ((if j = 0 then x 0 - 1 else 0) + (if j = 2 * k then x 0 - 1 else 0)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hiff := mod_zero_iff (a := 2 * k) hj (by omega)
      by_cases h0 : j = 0
      · subst h0
        have h2 : 0 ≠ 2 * k := by omega
        rw [if_pos rfl, if_neg h2, hx1 _ (fun e => h2 (hiff.1 e))]
        ring
      · by_cases h2 : j = 2 * k
        · rw [if_neg h0, if_pos h2, hx1 _ h0, hiff.2 h2]
          ring
        · rw [if_neg h0, if_neg h2, hx1 _ h0, hx1 _ (fun e => h2 (hiff.1 e))]
          ring
    rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega)),
      if_pos (Finset.mem_range.2 (by omega))]
    simp only [hx, if_pos rfl, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    ring
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [hx1 _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
      hx1 _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega), mul_one]
  · exact hx1 _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [hx1 _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
      hx1 _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
      hx1 _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    simp
