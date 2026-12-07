import OMAStatements.S_oeis_a202856
import Mathlib

namespace OMA.S_oeis_a202856

lemma ch_down (n k : ℕ) :
    (n.choose k : ℚ) = (n + 1).choose k * ((n + 1 : ℚ) - k) / (n + 1) := by
  rw [eq_div_iff (by positivity)]
  by_cases h : k ≤ n + 1
  · simpa [Nat.cast_sub h] using congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_mul_succ_eq n k)
  · simp [Nat.choose_eq_zero_of_lt (show n < k by omega),
      Nat.choose_eq_zero_of_lt (show n + 1 < k by omega)]

lemma ch_next (n k : ℕ) :
    (n.choose (k + 1) : ℚ) = ((n : ℚ) - k) * n.choose k / (k + 1) := by
  rw [eq_div_iff (by positivity)]
  by_cases h : k ≤ n
  · simpa [Nat.cast_sub h, mul_comm] using congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq n k)
  · simp [Nat.choose_eq_zero_of_lt (show n < k by omega),
      Nat.choose_eq_zero_of_lt (show n < k + 1 by omega)]

-- The summand at even index 2k, expressed through the central binomial coefficient.
noncomputable def F (m k : ℕ) : ℚ :=
  (m.choose (2 * k) : ℚ) * (2 ^ m / 4 ^ k) * (((2 * k).choose k : ℚ) ^ 2 / (k + 1) ^ 2)

-- Its forward difference in k gives the recurrence term by term.
noncomputable def G (m k : ℕ) : ℚ :=
  -8 * k * (k + 1) ^ 2 / (m + 3) * F (m + 3) k

lemma cb_succ (k : ℕ) : ((2 * (k + 1)).choose (k + 1) : ℚ) =
    2 * (2 * (k : ℚ) + 1) * (2 * k).choose k / (k + 1) := by
  rw [eq_div_iff (by positivity), mul_comm]
  exact_mod_cast Nat.succ_mul_centralBinom_succ k

set_option maxRecDepth 100000 in
lemma term (m k : ℕ) :
    24 * ((m : ℚ) + 1) * (m + 2) * F m k + (-4 * ((m : ℚ) - 2) * (m + 2)) * F (m + 1) k +
    (-2 * (3 * (m : ℚ) ^ 2 + 23 * m + 43)) * F (m + 2) k + ((m : ℚ) + 5) ^ 2 * F (m + 3) k =
    G m (k + 1) - G m k := by
  unfold G F
  rw [cb_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, ch_next (m + 3) (2 * k + 1),
    ch_next (m + 3) (2 * k), ch_down m (2 * k), ch_down (m + 1) (2 * k), ch_down (m + 2) (2 * k)]
  push_cast
  simp only [pow_add, add_assoc]
  norm_num
  field_simp
  ring

noncomputable def A (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), F n k

lemma F_zero (n k : ℕ) (h : n < 2 * k) : F n k = 0 := by
  simp [F, Nat.choose_eq_zero_of_lt h]

lemma extend {f : ℕ → ℚ} (n N : ℕ) (h : n + 1 ≤ N) (hf : ∀ k, n < k → f k = 0) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.range N, f k := by
  apply Finset.sum_subset (Finset.range_subset_range.mpr h)
  exact fun k _ hk => hf k (by simpa using hk)

lemma ext4 (m i : ℕ) (hi : i ≤ 3) :
    A (m + i) = ∑ k ∈ Finset.range (m + 4), F (m + i) k :=
  extend _ _ (by omega) fun k h => F_zero _ _ (by omega)

lemma rec_A (m : ℕ) :
    24 * ((m : ℚ) + 1) * (m + 2) * A m + (-4 * ((m : ℚ) - 2) * (m + 2)) * A (m + 1) +
    (-2 * (3 * (m : ℚ) ^ 2 + 23 * m + 43)) * A (m + 2) + ((m : ℚ) + 5) ^ 2 * A (m + 3) = 0 := by
  have h := ext4 m 0 (by decide)
  simp only [Nat.add_zero] at h
  rw [h, ext4 m 1 (by decide), ext4 m 2 (by decide), ext4 m 3 (by decide)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, term, Finset.sum_range_sub]
  simp [G, F_zero _ _ (show m + 3 < 2 * (m + 4) by omega)]

lemma cat_cast (j : ℕ) : (catalan j : ℚ) = ((2 * j).choose j : ℚ) / (j + 1) := by
  rw [eq_div_iff (by positivity), mul_comm]
  exact_mod_cast succ_mul_catalan_eq_centralBinom j

lemma a_cast (n : ℕ) : (a n : ℚ) = A n := by
  unfold a A
  push_cast
  let g (k : ℕ) : ℚ := (n.choose k : ℚ) * 2 ^ (n - k) * (c k : ℚ) ^ 2
  have hg : ∀ k, n < k → g k = 0 := fun k h => by simp [g, Nat.choose_eq_zero_of_lt h]
  change ∑ k ∈ Finset.range (n + 1), g k = _
  rw [extend n (2 * n + 1) (by omega) hg]
  calc
    _ = ∑ j ∈ Finset.range (n + 1), g (2 * j) := by
      symm
      rw [← Finset.sum_image (f := g) (g := fun j => 2 * j) (by intro x _ y _ h; simpa using h)]
      apply Finset.sum_subset
      · intro k hk
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        simp_all only [Finset.mem_range]; omega
      · intro k hk h
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at h hk
        by_cases hp : k % 2 = 0
        · exact absurd (by omega : 2 * (k / 2) = k) (h (k / 2) (by omega))
        · simp [g, c, hp]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : 2 * j ≤ n
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        simp only [g, c, F]
        rw [if_pos (by omega), show 2 * j / 2 = j by omega, cat_cast, Nat.add_sub_cancel_left, pow_add, pow_mul]
        norm_num
        field_simp
        simp
      · rw [hg _ (by omega), F_zero _ _ (by omega)]

end OMA.S_oeis_a202856

open OMA.S_oeis_a202856 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202856.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  apply Rat.intCast_injective
  push_cast
  simp only [a_cast]
  linear_combination rec_A m
