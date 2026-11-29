import OMAReductions.R_Erdos142_erdos_142_variants_lower_R20
import Mathlib

/-! A set with no non-trivial two-term progression has at most one element, so `r 2 N ≤ 1`.
The argument is the lemma `r_two_le_one` of the reduction Erdos142.erdos_142.variants.lower.R10. -/

open Erdos142

theorem OMAProofRTwo.r_two_le_one (N : ℕ) : r 2 N ≤ 1 := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, Finset.card_empty⟩
    intro T hT hAP
    have he : T = ∅ := Set.eq_empty_of_subset_empty (by simpa using hT)
    subst T
    exact (Set.not_isAPOfLength_empty (by decide) hAP).elim
  · rintro m ⟨S, -, hfree, rfl⟩
    by_contra! hc
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hc
    have noPair {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) : False := by
      have hs : ({x, y} : Set ℕ) ⊆ (S : Set ℕ) :=
        Set.insert_subset_iff.mpr ⟨hx, Set.singleton_subset_iff.mpr hy⟩
      exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hfree _ hs (Nat.isAPOfLength_pair hxy))
    exact (lt_or_gt_of_ne hne).elim (noPair ha hb) (noPair hb ha)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R20.H3 :=
  fun N => OMAProofRTwo.r_two_le_one N
