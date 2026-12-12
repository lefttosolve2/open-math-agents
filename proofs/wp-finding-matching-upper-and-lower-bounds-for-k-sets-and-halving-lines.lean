import OMAStatements.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines

/-!
# Halving chords of the parabolic point set `(k, k²)`, `k < 2n`

The orientation factors as `orient i j k = (j - i)(k - i)(k - j)`. For `i < j`, it is negative
exactly for `i < k < j` and positive exactly for `k < i` or `k > j`. So `j - i - 1` points lie
below the chord and `i + (2n - (j + 1))` above it, and the counts agree iff `j = i + n`.
-/

-- Problem: Wikipedia, k-sets and halving lines (parabolic configuration)
-- Credit: @SulkBash

open OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines Finset

namespace WPHalving

lemma orient_eq (i j k : ℕ) :
    orient i j k = ((j : ℤ) - i) * ((k : ℤ) - i) * ((k : ℤ) - j) := by
  unfold orient; ring

lemma below_eq (n i j : ℕ) (hij : i < j) (hj : j < 2 * n) : below n i j = Ioo i j := by
  ext k
  simp only [below, mem_filter, mem_range, mem_Ioo, orient_eq]
  have hji : (0 : ℤ) < (j : ℤ) - i := by omega
  constructor
  · rintro ⟨_, h⟩
    by_contra hk
    rcases not_and_or.mp hk with h1 | h1
    · have h2 : (k : ℤ) - i ≤ 0 := by omega
      have h3 : (k : ℤ) - j < 0 := by omega
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h2 h3.le, mul_pos hji (neg_pos.mpr h3)]
    · have h2 : 0 < (k : ℤ) - i := by omega
      have h3 : 0 ≤ (k : ℤ) - j := by omega
      nlinarith [mul_nonneg (mul_pos hji h2).le h3]
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    have a : 0 < (k : ℤ) - i := by omega
    have b : (k : ℤ) - j < 0 := by omega
    have := mul_pos hji a
    nlinarith

lemma above_eq (n i j : ℕ) (hij : i < j) (hj : j < 2 * n) :
    above n i j = range i ∪ Ioo j (2 * n) := by
  ext k
  simp only [above, mem_filter, mem_range, mem_union, mem_Ioo, orient_eq]
  have hji : (0 : ℤ) < (j : ℤ) - i := by omega
  constructor
  · rintro ⟨hk, h⟩
    by_contra hc
    push Not at hc
    have h2 : (i : ℤ) ≤ k := by omega
    have h3 : (k : ℤ) ≤ j := by omega
    have a : 0 ≤ (k : ℤ) - i := by omega
    have b : (k : ℤ) - j ≤ 0 := by omega
    have := mul_nonneg hji.le a
    nlinarith [mul_nonpos_of_nonneg_of_nonpos this b]
  · rintro (h | ⟨h1, h2⟩)
    · refine ⟨by omega, ?_⟩
      have a : (k : ℤ) - i < 0 := by omega
      have b : (k : ℤ) - j < 0 := by omega
      have := mul_neg_of_pos_of_neg hji a
      nlinarith [mul_pos_of_neg_of_neg this b]
    · refine ⟨h2, ?_⟩
      have a : 0 < (k : ℤ) - i := by omega
      have b : 0 < (k : ℤ) - j := by omega
      have := mul_pos hji a
      nlinarith [mul_pos this b]

end WPHalving

open WPHalving in
theorem OMA.solution :
    type_of% @OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.main := by
  intro n i j hij hj
  have hb : (below n i j).card = j - i - 1 := by
    rw [below_eq n i j hij hj, Nat.card_Ioo]
  have ha : (above n i j).card = i + (2 * n - (j + 1)) := by
    rw [above_eq n i j hij hj, card_union_of_disjoint, card_range, Nat.card_Ioo]
    · omega
    · rw [disjoint_left]
      intro k hk1 hk2
      simp only [mem_range, mem_Ioo] at hk1 hk2
      omega
  refine ⟨hb, ha, ?_⟩
  rw [hb, ha]
  omega
