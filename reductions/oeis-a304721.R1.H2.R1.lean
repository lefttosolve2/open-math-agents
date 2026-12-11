import OMAReductions.R_oeis_a304721_R1
import Mathlib.Tactic

-- Reduction oeis-a304721.R1.H2.R1 of step oeis-a304721.R1.H2
-- Credit: @para1lel
-- Source: https://oeis.org/A304721/b304721.txt

namespace OMA.R_oeis_a304721_R1_H2_R1

open OMA.S_oeis_a304721

/-- The 112 published witnesses. -/
private def knownTerms : List ℕ :=
  [2, 3, 5, 7, 9, 10, 11, 12, 13, 19, 21,
   23, 26, 28, 30, 39, 41, 46, 50, 51, 53, 55,
   57, 59, 77, 89, 93, 101, 113, 129, 149, 151, 153,
   161, 165, 178, 185, 189, 201, 221, 237, 245, 246, 297,
   364, 377, 489, 553, 581, 639, 653, 689, 725, 727, 729,
   736, 777, 889, 928, 945, 964, 977, 1017, 1211, 1697, 1751,
   1863, 2111, 2169, 2611, 2709, 7977, 8026, 9126, 12594, 14886, 22153,
   31178, 36169, 38602, 39702, 42453, 43617, 44417, 45965, 48377, 49889, 55953,
   56389, 56994, 63102, 78227, 83853, 93751, 147353, 147502, 176953, 196853, 234837,
   414253, 922927, 1010885, 1204802, 2091727, 2144953, 3131653, 3813802, 7034578, 9196727, 16130577,
   38029402, 180196927]

private theorem twice_le_four_pow (k : ℕ) : 2 * k ≤ 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 0 < (4 : ℕ) ^ k := pow_pos (by decide) _
    rw [pow_succ]
    omega

private theorem shift_strictMono : StrictMono (fun k : ℕ => 4 ^ k - k) :=
  strictMono_nat_of_lt_succ fun k => by
    have hle := twice_le_four_pow k
    have hpos : 0 < (4 : ℕ) ^ k := pow_pos (by decide) _
    change 4 ^ k - k < 4 ^ (k + 1) - (k + 1)
    rw [pow_succ]
    omega

private def boundedCount (n : ℕ) : ℕ :=
  ((Finset.range 14).filter
    (fun k => 4 ^ k - k < n ∧ Squarefree (n - (4 ^ k - k)))).card

private theorem count_eq_bounded (n : ℕ) (hn : n ≤ 4 ^ 14 - 14) : A n = boundedCount n := by
  unfold A boundedCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hshift, hfree⟩
    refine ⟨?_, hshift, hfree⟩
    by_contra! hge
    exact (not_lt_of_ge (le_trans hn (shift_strictMono.monotone hge))) hshift
  · rintro ⟨_, hshift, hfree⟩
    have hle := twice_le_four_pow k
    exact ⟨by omega, hshift, hfree⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem known_check :
    knownTerms.all (fun n => decide (0 < n ∧ n ≤ 4 ^ 14 - 14 ∧ boundedCount n = 1)) = true := by
  decide +kernel

private theorem known_valid {n : ℕ} (hn : n ∈ knownTerms) : 1 ≤ n ∧ n ≤ 4 ^ 14 - 14 ∧ P n := by
  have hc := List.all_eq_true.mp known_check n hn
  obtain ⟨hpos, hbound, hcount⟩ := of_decide_eq_true hc
  exact ⟨hpos, hbound, hpos, (count_eq_bounded n hbound).trans hcount⟩

/-- Bound the number of witnesses before the fifteenth shift can contribute. -/
def H1 : Prop := ((Finset.Icc 1 (4 ^ 14 - 14)).filter P).card ≤ 112

/-- Exclude witnesses in the tail where additional shifts can contribute. -/
def H2 : Prop := ∀ n : ℕ, 4 ^ 14 - 14 < n → ¬ P n

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_oeis_a304721_R1.H2 := by
  intro hfinite htail
  let bounded := (Finset.Icc 1 (4 ^ 14 - 14)).filter P
  have hknown : knownTerms.toFinset.card = 112 := by decide +kernel
  have hsubset : knownTerms.toFinset ⊆ bounded := by
    intro n hn
    obtain ⟨hpos, hb, hp⟩ := known_valid (List.mem_toFinset.mp hn)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hb⟩, hp⟩
  have hset : {n : ℕ | P n} = (bounded : Set ℕ) := by
    ext n
    change P n ↔ n ∈ (Finset.Icc 1 (4 ^ 14 - 14)).filter P
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun hn => ⟨⟨hn.1, ?_⟩, hn⟩, And.right⟩
    by_contra! hb
    exact htail n hb hn
  change {n : ℕ | P n}.ncard = 112
  rw [hset, Set.ncard_coe_finset]
  apply le_antisymm hfinite
  simpa only [hknown] using Finset.card_le_card hsubset

end OMA.R_oeis_a304721_R1_H2_R1
