import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13
import Mathlib
/-!
Erdős 142, step lower.R4.H1.R13.H1: r_k(M) ≤ r_k(M + N) ≤ r_k(M) + r_k(N) for all k, M, N.

Monotonicity: a progression-free subset of [1, M] is a progression-free subset of [1, M + N].
Subadditivity: split a progression-free S ⊆ [1, M + N] into its part in [1, M] and the
translate by -M of its part in (M, M + N]; subsets and translates of progression-free sets are
progression free, so the two parts have at most r_k(M) and r_k(N) elements.
No assumption on k is needed: the supremum defining r_k is taken in ℕ over a set of
cardinalities bounded by the length of the interval.

The three lemmas are adapted from the inline lemmas card_le_maxCard, isAPOfLength_translate
and maxCard_add_le of the merged reduction lower.R2 of this problem.
-/

namespace E142SubAdd

/-- A progression-free subset of an interval is no larger than the extremal function. -/
theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

/-- Monotonicity in the length of the interval. -/
theorem maxCard_le_add (k M N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k M ≤ Set.IsAPOfLengthFree.maxCard k (M + N) := by
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  exact card_le_maxCard (hS.trans (Finset.Icc_subset_Icc_right (Nat.le_add_right M N))) hfree

/-- A translate of an arithmetic progression is an arithmetic progression of the same length. -/
theorem isAPOfLength_translate {t : Set ℕ} {k : ℕ} (ht : t.IsAPOfLength k) (M : ℕ) :
    ((fun x : ℕ ↦ M + x) '' t).IsAPOfLength k := by
  obtain ⟨a, d, hc, ht⟩ := ht
  refine ⟨M + a, d, ?_, ?_⟩
  · have hi : Function.Injective (fun x : ℕ ↦ M + x) := fun _ _ h ↦ Nat.add_left_cancel h
    simpa only [ENat.card_coe_set_eq, hi.encard_image] using hc
  · rw [ht]
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by simp [Nat.add_assoc]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp [Nat.add_assoc]⟩

/-- Subadditivity in the length of the interval. -/
theorem maxCard_add_le (k M N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k (M + N) ≤
      Set.IsAPOfLengthFree.maxCard k M + Set.IsAPOfLengthFree.maxCard k N := by
  classical
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  have hL : (S.filter fun x ↦ x ≤ M).card ≤ Set.IsAPOfLengthFree.maxCard k M := by
    apply card_le_maxCard
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · intro t ht h
      apply hfree t _ h
      exact ht.trans (fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)
  have hT : ((S.filter fun x ↦ ¬ x ≤ M).image fun x ↦ x - M).card ≤
      Set.IsAPOfLengthFree.maxCard k N := by
    apply card_le_maxCard
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      have hyMN := (Finset.mem_Icc.mp (hS hyS)).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t ht h
      apply hfree ((fun x : ℕ ↦ M + x) '' t) _ (isAPOfLength_translate h M)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (ht hx))
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      change M + (y - M) ∈ S
      rwa [Nat.add_sub_of_le (by omega : M ≤ y)]
  have hRT : ((S.filter fun x ↦ ¬ x ≤ M).image fun x ↦ x - M).card =
      (S.filter fun x ↦ ¬ x ≤ M).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    have hxM := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hyM := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    change x - M = y - M at h
    omega
  have hLR : (S.filter fun x ↦ x ≤ M).card + (S.filter fun x ↦ ¬ x ≤ M).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  omega

end E142SubAdd

/-- The extremal function is monotone and subadditive in the length of the interval. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13.H1 :=
  fun k M N => ⟨E142SubAdd.maxCard_le_add k M N, E142SubAdd.maxCard_add_le k M N⟩
