import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1
import Mathlib

open Finset EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R1
open scoped Classical

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H2
-- Credit: @BeardMatt
-- uses note #257955
-- A horizontal four-point line is the full level set of the second coordinate.
-- Distinct levels are disjoint, so four times the number of lines is at most the number of points.

lemma horizontal_line_eq {p q : ℝ²} (hpq : p ≠ q) (h1 : p 1 = q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 1 = p 1} := by
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply_module, h1]
    ring
  · intro hu1
    have h0 : q 0 - p 0 ≠ 0 := by
      intro h
      apply hpq
      ext i
      fin_cases i
      · change p 0 = q 0
        linarith
      · exact h1
    refine ⟨(u 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i
    fin_cases i
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (1 - (u 0 - p 0) / (q 0 - p 0)) * p 0 + ((u 0 - p 0) / (q 0 - p 0)) * q 0 = u 0
      field_simp [h0]
      ring
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (1 - (u 0 - p 0) / (q 0 - p 0)) * p 1 + ((u 0 - p 0) / (q 0 - p 0)) * q 1 = u 1
      rw [hu1, ← h1]
      ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1.H2 := by
  intro S A hA
  let H := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let pts : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun r => r ∈ L)
  have hfour : ∀ L ∈ H, (pts L).card = 4 := by
    intro L hL
    exact four_points (hA L (mem_filter.mp hL).1)
  have hdisj : (H : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro L hL M hM hne
    apply disjoint_left.mpr
    intro r hrL hrM
    obtain ⟨hLA, p, hp, q, hq, hpL, hqL, hpq, hy⟩ := mem_filter.mp hL
    obtain ⟨hMA, p', hp', q', hq', hpM, hqM, hpq', hy'⟩ := mem_filter.mp hM
    have hLline : line[ℝ, p, q] = L := line_through (hA L hLA) hpL hqL hpq
    have hMline : line[ℝ, p', q'] = M := line_through (hA M hMA) hpM hqM hpq'
    have hLset : (L : Set ℝ²) = {u : ℝ² | u 1 = p 1} := by
      rw [← hLline]
      exact horizontal_line_eq hpq hy
    have hMset : (M : Set ℝ²) = {u : ℝ² | u 1 = p' 1} := by
      rw [← hMline]
      exact horizontal_line_eq hpq' hy'
    have hrL' : r ∈ L := (mem_filter.mp hrL).2
    have hrM' : r ∈ M := (mem_filter.mp hrM).2
    have hr1 : r 1 = p 1 := by
      have : r ∈ {u : ℝ² | u 1 = p 1} := by
        rw [← hLset]
        exact hrL'
      simpa using this
    have hr1' : r 1 = p' 1 := by
      have : r ∈ {u : ℝ² | u 1 = p' 1} := by
        rw [← hMset]
        exact hrM'
      simpa using this
    have hsames : (L : Set ℝ²) = (M : Set ℝ²) := by
      have hpy : p 1 = p' 1 := hr1.symm.trans hr1'
      rw [hLset, hMset, hpy]
    exact hne (SetLike.ext (fun u => by
      change u ∈ (L : Set ℝ²) ↔ u ∈ (M : Set ℝ²)
      rw [hsames]))
  have hsub : H.biUnion pts ⊆ S := by
    intro r hr
    obtain ⟨L, _, hrL⟩ := mem_biUnion.mp hr
    exact (mem_filter.mp hrL).1
  have hs : (∑ L ∈ H, (pts L).card) = H.card * 4 := by
    simp [sum_congr rfl (fun L hL => hfour L hL)]
  suffices 4 * H.card ≤ S.card by simpa [H] using this
  calc
    4 * H.card = H.card * 4 := by ring
    _ = ∑ L ∈ H, (pts L).card := hs.symm
    _ = (H.biUnion pts).card := (card_biUnion hdisj).symm
    _ ≤ S.card := card_le_card hsub
