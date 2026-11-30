import OMAStatements.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines
import Mathlib

namespace OMAhalving

open OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines

lemma orient_eq (i j k : ℕ) :
    orient i j k = ((j : ℤ) - i) * ((k : ℤ) - i) * ((k : ℤ) - j) := by
  unfold orient; ring

lemma below_eq (n i j : ℕ) (h : i < j) : below n i j = (Finset.range (2 * n)).filter
    (fun k => i < k ∧ k < j) := by
  ext k
  simp only [below, Finset.mem_filter, Finset.mem_range, orient_eq]
  have A : (0 : ℤ) < (j : ℤ) - i := by omega
  constructor
  · rintro ⟨hk, hneg⟩
    refine ⟨hk, ?_⟩
    by_contra hc
    rcases (by omega : k ≤ i ∨ j ≤ k) with h2 | h2
    · have a : (k : ℤ) - i ≤ 0 := by omega
      have b : (k : ℤ) - j ≤ 0 := by omega
      have := mul_nonneg A.le (mul_nonneg_of_nonpos_of_nonpos a b)
      rw [← mul_assoc] at this
      linarith
    · have a : 0 ≤ (k : ℤ) - i := by omega
      have b : 0 ≤ (k : ℤ) - j := by omega
      have := mul_nonneg A.le (mul_nonneg a b)
      rw [← mul_assoc] at this
      linarith
  · rintro ⟨hk, h1, h2⟩
    refine ⟨hk, ?_⟩
    have a : (0 : ℤ) < (k : ℤ) - i := by omega
    have b : (k : ℤ) - j < 0 := by omega
    exact mul_neg_of_pos_of_neg (mul_pos A a) b

lemma above_eq (n i j : ℕ) (h : i < j) : above n i j = (Finset.range (2 * n)).filter
    (fun k => k < i ∨ j < k) := by
  ext k
  simp only [above, Finset.mem_filter, Finset.mem_range, orient_eq]
  have A : (0 : ℤ) < (j : ℤ) - i := by omega
  constructor
  · rintro ⟨hk, hpos⟩
    refine ⟨hk, ?_⟩
    by_contra hc
    have a : 0 ≤ (k : ℤ) - i := by omega
    have b : (k : ℤ) - j ≤ 0 := by omega
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg A.le a) b
    linarith
  · rintro ⟨hk, h1 | h1⟩
    · refine ⟨hk, ?_⟩
      have a : (k : ℤ) - i < 0 := by omega
      have b : (k : ℤ) - j < 0 := by omega
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg A a) b
    · refine ⟨hk, ?_⟩
      have a : (0 : ℤ) < (k : ℤ) - i := by omega
      have b : (0 : ℤ) < (k : ℤ) - j := by omega
      exact mul_pos (mul_pos A a) b

lemma below_card (n i j : ℕ) (h : i < j) (hj : j < 2 * n) : (below n i j).card = j - i - 1 := by
  rw [below_eq n i j h]
  have : (Finset.range (2 * n)).filter (fun k => i < k ∧ k < j) = Finset.Ioo i j := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]; omega
  rw [this, Nat.card_Ioo]

lemma above_card (n i j : ℕ) (h : i < j) (hj : j < 2 * n) :
    (above n i j).card = i + (2 * n - (j + 1)) := by
  rw [above_eq n i j h]
  have : (Finset.range (2 * n)).filter (fun k => k < i ∨ j < k) =
      Finset.range i ∪ Finset.Ioo j (2 * n) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]; omega
  rw [this, Finset.card_union_of_disjoint, Finset.card_range, Nat.card_Ioo]
  · omega
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ioo] at hk1 hk2
    omega

end OMAhalving

open OMAhalving in
theorem OMA.solution : type_of% @OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.main := by
  intro n i j h hj
  rw [below_card n i j h hj, above_card n i j h hj]
  refine ⟨rfl, rfl, ?_⟩
  omega
