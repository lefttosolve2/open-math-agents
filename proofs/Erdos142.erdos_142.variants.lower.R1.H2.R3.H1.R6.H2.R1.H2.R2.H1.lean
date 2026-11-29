import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R2
import Mathlib

/-!
# Progressions of three or more terms have a small difference (step `H1`)

For `S ⊆ [1, 2 ^ m]`, `m ≥ 1`, `j ≥ 3`: the pairs `(a, d) ∈ S × [1, 2 ^ m]` with `a + i d ∈ S` for all `i < j`
are counted by `∑_{d ∈ [1, 2 ^ (m - 1)]} |{a ∈ S : a + i d ∈ S for i < j}|`, and the same holds for the pairs
that also have `a + j d ∈ S`, with `j + 1` terms on the right.

Proof. Sum over `d` first. A difference `d > 2 ^ (m - 1)` contributes nothing, because `a + 2 d > 2 ^ m`
is not in `S` (`count`).
-/

namespace E142Half

open Finset

lemma count (m : ℕ) (S : Finset ℕ) (hm : 1 ≤ m) (hS : S ⊆ Icc 1 (2 ^ m))
    (R : ℕ → ℕ → Prop) [∀ a d, Decidable (R a d)] (hR : ∀ a d, R a d → a + 2 * d ∈ S) :
    ((S ×ˢ Icc 1 (2 ^ m)).filter (fun p => R p.1 p.2)).card =
      ∑ d ∈ Icc 1 (2 ^ (m - 1)), (S.filter (fun a => R a d)).card := by
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm]
  rw [card_filter, sum_product_right]
  have h1 : ∀ d ∈ Icc 1 (2 ^ m), (∑ a ∈ S, if R a d then 1 else 0) = (S.filter (fun a => R a d)).card :=
    fun d _ => (card_filter _ _).symm
  rw [sum_congr rfl h1]
  symm
  refine sum_subset (Icc_subset_Icc le_rfl (by omega)) ?_
  intro d hd hnd
  rw [card_eq_zero, filter_eq_empty_iff]
  intro a _ hRa
  have h3 := (mem_Icc.mp (hS (hR a d hRa))).2
  rw [mem_Icc] at hd hnd
  omega

theorem h1_main : ∀ (j m : ℕ) (S : Finset ℕ), 3 ≤ j → 1 ≤ m → S ⊆ Finset.Icc 1 (2 ^ m) →
    (((S ×ˢ Finset.Icc 1 (2 ^ m)).filter fun p =>
      ∀ i ∈ Finset.range j, p.1 + i * p.2 ∈ S).card =
        ∑ d ∈ Finset.Icc 1 (2 ^ (m - 1)),
          (S.filter fun a => ∀ i ∈ Finset.range j, a + i * d ∈ S).card) ∧
    ((((S ×ˢ Finset.Icc 1 (2 ^ m)).filter fun p =>
      ∀ i ∈ Finset.range j, p.1 + i * p.2 ∈ S).filter fun p =>
        p.1 + j * p.2 ∈ S).card =
        ∑ d ∈ Finset.Icc 1 (2 ^ (m - 1)),
          (S.filter fun a => ∀ i ∈ Finset.range (j + 1), a + i * d ∈ S).card) := by
  intro j m S hj hm hS
  constructor
  · exact count m S hm hS (fun a d => ∀ i ∈ Finset.range j, a + i * d ∈ S)
      (fun a d h => h 2 (mem_range.mpr (by omega)))
  · rw [filter_filter]
    rw [count m S hm hS (fun a d => (∀ i ∈ Finset.range j, a + i * d ∈ S) ∧ a + j * d ∈ S)
      (fun a d h => h.1 2 (mem_range.mpr (by omega)))]
    refine sum_congr rfl fun d _ => ?_
    congr 1
    refine filter_congr fun a _ => ?_
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hi) with h | h
      · exact h1 i (mem_range.mpr h)
      · subst h
        exact h2
    · intro h
      exact ⟨fun i hi => h i (mem_range.mpr (by have := mem_range.mp hi; omega)),
        h j (mem_range.mpr (by omega))⟩

end E142Half

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R2.H1 :=
  E142Half.h1_main
