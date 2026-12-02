import OMAStatements.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines
import Mathlib

theorem OMA.solution : type_of% @OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.main := by
  intro n i j hij hjn
  have hfactor (k : ℕ) :
      OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.orient i j k =
        ((j : ℤ) - i) * (((k : ℤ) - i) * ((k : ℤ) - j)) := by
    unfold OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.orient
    ring
  have hji : 0 < (j : ℤ) - i := by omega
  have hbelow : OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.below
      n i j = Finset.Ico (i + 1) j := by
    ext k
    simp only [OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.below,
      Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hfactor, mul_neg_iff]
    omega
  have habove : OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.above
      n i j = Finset.range i ∪ Finset.Ico (j + 1) (2 * n) := by
    ext k
    simp only [OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.above,
      Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_union, hfactor,
      mul_pos_iff]
    omega
  have hdis : Disjoint (Finset.range i) (Finset.Ico (j + 1) (2 * n)) := by
    rw [Finset.disjoint_left]
    intro k hk hl
    have hk' := Finset.mem_range.mp hk
    have hl' := (Finset.mem_Ico.mp hl).1
    omega
  rw [hbelow, habove, Finset.card_union_of_disjoint hdis, Finset.card_range,
    Nat.card_Ico, Nat.card_Ico]
  exact ⟨by omega, rfl, by omega⟩
