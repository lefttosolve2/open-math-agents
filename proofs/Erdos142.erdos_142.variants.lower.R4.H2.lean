import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4
import Mathlib

/-!
# Pre-verified proof of PR #39723 H2 (`∀ N : ℕ, r 2 N ≤ 1`)
Credit: @DPS0340
-/

namespace Scratch39723H2

open Finset Erdos142

private lemma apFree2_no_pair {S : Finset ℕ} (hf : (S : Set ℕ).IsAPOfLengthFree 2) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 2, a + i * d ∈ S := by
  rintro ⟨a, d, hd, hterms⟩
  let f (i : ℕ) := a + i * d
  let T := (Finset.range 2).image f
  have hfinj : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (2 : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = 2 := by simp [T, Finset.card_image_of_injective _ hfinj]
  have hsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hk' : (1 : ℕ∞) < (2 : ℕ∞) := by decide
  exact hk'.not_ge (hf _ hsub ⟨a, d, by simp [hcard], hT⟩)

theorem r_two_le_one : ∀ N : ℕ, r 2 N ≤ 1 := by
  classical
  intro N
  unfold r Set.IsAPOfLengthFree.maxCard
  refine csSup_le ⟨0, ∅, empty_subset _, fun T hT h => (Set.not_isAPOfLength_empty
    (by decide) (Set.subset_empty_iff.mp (by simpa using hT) ▸ h)).elim, rfl⟩ ?_
  rintro _ ⟨S, -, hf, rfl⟩
  by_contra! hgt
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hgt
  have hno := apFree2_no_pair hf
  rcases lt_or_gt_of_ne hne with hlt | hgt'
  · refine hno ⟨x, y - x, by omega, fun i hi => ?_⟩
    interval_cases i
    · simpa using hx
    · rw [one_mul, Nat.add_sub_of_le hlt.le]; exact hy
  · refine hno ⟨y, x - y, by omega, fun i hi => ?_⟩
    interval_cases i
    · simpa using hy
    · rw [one_mul, Nat.add_sub_of_le hgt'.le]; exact hx

end Scratch39723H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4.H2 := Scratch39723H2.r_two_le_one
