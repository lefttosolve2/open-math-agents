import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R3
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A point of S lies on few 4-point lines

Hypothesis H1 of
`Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R2.H3.R3`:
if `A` is a finite set of 4-point lines of `S`, then for any `p ∈ S`
one has `3 * |{L ∈ A | p ∈ L}| + 1 ≤ |S|`.
-/

-- Credit: @tkx2bank-cyber

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R3.H1 := by
  intro S _hnc A hA p hp
  set Ap := A.filter (fun L => p ∈ L)
  let other (L : AffineSubspace ℝ ℝ²) : Finset ℝ² :=
    S.filter (fun q => q ∈ L ∧ q ≠ p)
  have hL4 : ∀ L ∈ Ap, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ p ∈ L := by
    intro L hL
    exact ⟨hA L (mem_filter.mp hL).1, (mem_filter.mp hL).2⟩
  have hcard_line : ∀ L ∈ Ap, (S.filter (fun q => q ∈ L)).card = 4 := by
    intro L hL
    have hn : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := (hL4 L hL).1.2
    have heq : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
        (S.filter (fun q => q ∈ L) : Set ℝ²) := by
      ext q
      simp [and_comm]
    rw [heq, Set.ncard_coe_finset] at hn
    exact hn
  have hother : ∀ L ∈ Ap, (other L).card = 3 := by
    intro L hL
    have hpL : p ∈ S.filter (fun q => q ∈ L) :=
      mem_filter.mpr ⟨hp, (hL4 L hL).2⟩
    have hfilter :
        other L = (S.filter (fun q => q ∈ L)).erase p := by
      ext q
      simp only [other, mem_filter, mem_erase]
      constructor
      · intro ⟨hqS, hqL, hqp⟩
        exact ⟨hqp, hqS, hqL⟩
      · intro ⟨hqp, hqS, hqL⟩
        exact ⟨hqS, hqL, hqp⟩
    rw [hfilter, card_erase_of_mem hpL, hcard_line L hL]
  have hdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint other := by
    intro L hL M hM hLM
    refine disjoint_iff_ne.mpr ?_
    intro q hq r hr hqr
    subst r
    have hqL : q ∈ L ∧ q ≠ p := (mem_filter.mp hq).2
    have hqM : q ∈ M ∧ q ≠ p := (mem_filter.mp hr).2
    obtain ⟨⟨a, _haS, b, _hbS, _hab, hLab⟩, _⟩ := (hL4 L hL).1
    obtain ⟨⟨c, _hcS, d, _hdS, _hcd, hMcd⟩, _⟩ := (hL4 M hM).1
    have hp_lineL : p ∈ line[ℝ, a, b] := by
      rw [hLab]; exact (hL4 L hL).2
    have hq_lineL : q ∈ line[ℝ, a, b] := by
      rw [hLab]; exact hqL.1
    have hLpq : L = line[ℝ, p, q] := by
      rw [← hLab]
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne
        hp_lineL hq_lineL hqL.2.symm).symm
    have hp_lineM : p ∈ line[ℝ, c, d] := by
      rw [hMcd]; exact (hL4 M hM).2
    have hq_lineM : q ∈ line[ℝ, c, d] := by
      rw [hMcd]; exact hqM.1
    have hMpq : M = line[ℝ, p, q] := by
      rw [← hMcd]
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne
        hp_lineM hq_lineM hqM.2.symm).symm
    exact hLM (hLpq.trans hMpq.symm)
  have hsub : Ap.disjiUnion other hdisj ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, hL, hqL⟩ := mem_disjiUnion.mp hq
    exact mem_erase.mpr ⟨(mem_filter.mp hqL).2.2, (mem_filter.mp hqL).1⟩
  have h3 : (Ap.disjiUnion other hdisj).card = 3 * Ap.card := by
    rw [card_disjiUnion, sum_congr rfl fun L hL => hother L hL, sum_const, Nat.nsmul_eq_mul,
      mul_comm]
  have hle : (Ap.disjiUnion other hdisj).card ≤ (S.erase p).card := card_le_card hsub
  have herase : (S.erase p).card = S.card - 1 := card_erase_of_mem hp
  have hcalc : 3 * Ap.card ≤ S.card - 1 := by
    rw [← herase, ← h3]
    exact hle
  have : 1 ≤ S.card := Nat.succ_le_of_lt (card_pos.mpr ⟨p, hp⟩)
  omega
