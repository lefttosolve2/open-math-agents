import OMAStatements.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines
import Mathlib

/-!
`orient i j k = (j - i)(k - i)(k - j)`: for `i < j` it is negative exactly for `i < k < j` and
positive exactly for `k < i` or `j < k`.
-/

open OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines in
theorem OMA.solution :
    type_of% @OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.main := by
  intro n i j hij hj
  have hfac : ∀ k : ℕ, orient i j k = ((j : ℤ) - i) * ((k : ℤ) - i) * ((k : ℤ) - j) := by
    intro k
    unfold orient
    ring
  have hb : ∀ k : ℕ, orient i j k < 0 ↔ i < k ∧ k < j := by
    intro k
    rw [hfac k, mul_neg_iff, mul_pos_iff, mul_neg_iff]
    omega
  have ha : ∀ k : ℕ, 0 < orient i j k ↔ k < i ∨ j < k := by
    intro k
    rw [hfac k, mul_pos_iff, mul_pos_iff, mul_neg_iff]
    omega
  have e1 : below n i j = Finset.Ioo i j := by
    ext k
    simp only [below, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo, hb]
    omega
  have e2 : above n i j = Finset.range i ∪ Finset.Ioo j (2 * n) := by
    ext k
    simp only [above, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo, ha]
    omega
  have hd : Disjoint (Finset.range i) (Finset.Ioo j (2 * n)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_Ioo] at hk2
    omega
  have c1 : (below n i j).card = j - i - 1 := by rw [e1, Nat.card_Ioo]
  have c2 : (above n i j).card = i + (2 * n - (j + 1)) := by
    rw [e2, Finset.card_union_of_disjoint hd, Finset.card_range, Nat.card_Ioo]
    omega
  refine ⟨c1, c2, ?_⟩
  rw [c1, c2]
  omega
