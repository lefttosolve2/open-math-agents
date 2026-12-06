import OMAStatements.S_mo_504205
import Mathlib

namespace MO504205P

theorem alt (N : ℕ) : ∀ t : ℝ, 0 < t →
    0 ≤ ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i / (t + i) ∧
    ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i / (t + i) ≤ 1 / t ∧
    (0 < N → 0 < ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i / (t + i)) := by
  induction N with
  | zero =>
    intro t ht
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ⟨le_refl _, by positivity, fun h => absurd h (lt_irrefl 0)⟩
  | succ N ih =>
    intro t ht
    have h1 := ih (t + 1) (by linarith)
    have hs : ∑ i ∈ Finset.range (N + 1), (-1 : ℝ) ^ i / (t + i)
        = 1 / t - ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i / ((t + 1) + i) := by
      rw [Finset.sum_range_succ']
      have : ∀ i ∈ Finset.range N, (-1 : ℝ) ^ (i + 1) / (t + ((i + 1 : ℕ) : ℝ))
          = -((-1 : ℝ) ^ i / ((t + 1) + i)) := by
        intro i _
        have e : t + ((i + 1 : ℕ) : ℝ) = (t + 1) + i := by push_cast; ring
        rw [e, pow_succ]
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
      simp
      ring
    rw [hs]
    have hlt : 1 / (t + 1) < 1 / t := by
      apply one_div_lt_one_div_of_lt ht; linarith
    have hpos : 0 < 1 / (t + 1) := by positivity
    refine ⟨by linarith [h1.2.1], by linarith [h1.1], fun _ => by linarith [h1.2.1]⟩

theorem negpow (n j : ℕ) (hj : j ≤ n) : (-1 : ℝ) ^ (n - j) = (-1) ^ n * (-1) ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left, pow_add]
  have h : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  linear_combination (-(-1 : ℝ) ^ d) * h

theorem refl (m : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / (x - k)
      = (-1) ^ m * ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j / ((x - m) + j) := by
  rw [← Finset.sum_range_reflect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have e1 : m + 1 - 1 - j = m - j := by omega
  rw [e1, negpow m j hj', Nat.cast_sub hj']
  have e2 : x - ((m : ℝ) - j) = (x - m) + j := by ring
  rw [e2]
  ring

theorem tail (m N : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range N, (-1 : ℝ) ^ (m + 1 + j) / (x - ((m + 1 + j : ℕ) : ℝ))
      = (-1) ^ m * ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((m + 1 - x) + j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have e : x - ((m + 1 + j : ℕ) : ℝ) = -((m + 1 - x) + j) := by push_cast; ring
  rw [e, pow_add, pow_add, div_neg]
  ring

theorem Dne (n : ℕ) (x : ℝ) (hx : ∀ m : ℕ, m ≤ n → x ≠ m) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (x - k) ≠ 0 := by
  by_cases hneg : x < 0
  · have e : ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (x - k)
        = -∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (-x + k) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      have e2 : x - (k : ℝ) = -(-x + k) := by ring
      rw [e2, div_neg]
    rw [e]
    have := (alt (n + 1) (-x) (by linarith)).2.2 (Nat.succ_pos n)
    linarith
  by_cases hbig : (n : ℝ) < x
  · rw [refl n x]
    have := (alt (n + 1) (x - n) (by linarith)).2.2 (Nat.succ_pos n)
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt this)
  push Not at hneg hbig
  set m := ⌊x⌋₊ with hm
  have hm1 : (m : ℝ) ≤ x := Nat.floor_le hneg
  have hm2 : x < m + 1 := Nat.lt_floor_add_one x
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := le_trans hm1 hbig
    exact_mod_cast this
  have hxm : (m : ℝ) < x := lt_of_le_of_ne hm1 (fun h => hx m hmn h.symm)
  have hmn' : m < n := by
    rcases Nat.lt_or_ge m n with h | h
    · exact h
    · exfalso
      have hmn2 : m = n := le_antisymm hmn h
      have : (n : ℝ) < x := by rw [← hmn2]; exact hxm
      linarith
  have hn : n + 1 = (m + 1) + (n - m) := by omega
  rw [hn, Finset.sum_range_add, refl m x]
  have e3 : ∑ j ∈ Finset.range (n - m), (-1 : ℝ) ^ (m + 1 + j) / (x - ((m + 1 + j : ℕ) : ℝ))
      = (-1) ^ m * ∑ j ∈ Finset.range (n - m), (-1 : ℝ) ^ j / ((m + 1 - x) + j) := tail m (n - m) x
  rw [e3, ← mul_add]
  have a1 := (alt (m + 1) (x - m) (by linarith)).2.2 (Nat.succ_pos m)
  have a2 := (alt (n - m) (m + 1 - x) (by linarith)).1
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by linarith)

end MO504205P

open MO504205P in
theorem OMA.solution : type_of% @OMA.S_mo_504205.main := by
  intro n x
  unfold OMA.S_mo_504205.P
  by_cases hint : ∃ m : ℕ, m ≤ n ∧ x = m
  · obtain ⟨m, hmn, rfl⟩ := hint
    have hmr : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)
    rw [Finset.sum_eq_single m]
    · apply mul_ne_zero (pow_ne_zero _ (by norm_num))
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hjm : j ≠ m := Finset.ne_of_mem_erase hj
      rw [sub_ne_zero]
      exact_mod_cast hjm.symm
    · intro k _ hkm
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (i := m) (Finset.mem_erase.mpr ⟨fun h => hkm h.symm, hmr⟩)
      simp
    · intro h; exact absurd hmr h
  · push Not at hint
    have hx : ∀ m : ℕ, m ≤ n → x ≠ m := hint
    have hQ : ∏ j ∈ Finset.range (n + 1), (x - (j : ℝ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact sub_ne_zero.mpr (hx j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    have e : ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * ∏ j ∈ (Finset.range (n + 1)).erase k, (x - j)
        = (∏ j ∈ Finset.range (n + 1), (x - (j : ℝ))) *
          ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (x - k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk0 : x - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (hx k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      have h1 := Finset.mul_prod_erase (Finset.range (n + 1)) (fun j : ℕ => x - (j : ℝ)) hk
      rw [← h1]
      field_simp
    rw [e]
    exact mul_ne_zero hQ (Dne n x hx)
