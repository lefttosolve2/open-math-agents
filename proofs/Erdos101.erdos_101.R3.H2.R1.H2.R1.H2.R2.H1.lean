import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Twelve times the number of four-point lines

For a finite point set `S` in the plane and a family `A` of lines each of which contains exactly
four points of `S`, we show `12 * A.card ≤ S.card * S.card - S.card`.

Each such line contains `4.choose 2 = 6` pairs of points of `S`, and two distinct lines share at
most one point of `S` (two distinct points determine the unique line through them). Hence the
six-element families of pairs attached to the lines of `A` are pairwise disjoint subsets of the
`S.card.choose 2` pairs of points of `S`, which gives `6 * A.card ≤ S.card * S.card / 2`.

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction
-- Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R2. Credit: @trnorga
-/

open EuclideanGeometry
open scoped Classical
open Erdos101

namespace OMA.RichLines

variable {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}

/-- A line counting four points of `S` contains exactly four points of `S`. -/
lemma line_card_filter (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have h := hL.2
  have hset : (L : Set ℝ²) ∩ (S : Set ℝ²) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [hset] at h
  rwa [Set.ncard_coe_finset] at h

/-- The line through two distinct points is one dimensional. -/
lemma finrank_line_pair {p q : ℝ²} (hne : p ≠ q) :
    Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
  show Module.finrank ℝ (affineSpan ℝ ({p, q} : Set ℝ²)).direction = 1
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (by rwa [vsub_ne_zero])

/-- A line counted by `linesWithPointsFor 4` is one dimensional. -/
lemma finrank_line (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    Module.finrank ℝ L.direction = 1 := by
  obtain ⟨⟨p, -, q, -, hpq, rfl⟩, -⟩ := hL
  exact finrank_line_pair hpq

/-- Two distinct points on a line counted by `linesWithPointsFor 4` determine that line. -/
lemma line_eq_of_mem (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  have hle : line[ℝ, p, q] ≤ L := by
    rw [affineSpan_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  have hdir : (line[ℝ, p, q]).direction = L.direction := by
    refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
    rw [finrank_line_pair hne, finrank_line hL]
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle

end OMA.RichLines

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2.H1 := by
  intro S A hA
  classical
  have hQcard : ∀ L ∈ A, ((S.filter (fun p => p ∈ L)).powersetCard 2).card = 6 := by
    intro L hL
    rw [Finset.card_powersetCard, OMA.RichLines.line_card_filter (S := S) (hA L hL)]
    decide
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (S.filter (fun p => p ∈ L)).powersetCard 2) := by
    intro L₁ h₁ L₂ h₂ hne
    refine Finset.disjoint_left.2 ?_
    intro P hP₁ hP₂
    simp only [Finset.mem_powersetCard] at hP₁ hP₂
    obtain ⟨hsub₁, hcard⟩ := hP₁
    obtain ⟨hsub₂, -⟩ := hP₂
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hcard
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter] at hsub₁ hsub₂
    have h1 : line[ℝ, p, q] = L₁ := OMA.RichLines.line_eq_of_mem (hA L₁ h₁) hsub₁.1.2 hsub₁.2.2 hpq
    have h2 : line[ℝ, p, q] = L₂ := OMA.RichLines.line_eq_of_mem (hA L₂ h₂) hsub₂.1.2 hsub₂.2.2 hpq
    exact hne (h1.symm.trans h2)
  have hsum : ∑ L ∈ A, ((S.filter (fun p => p ∈ L)).powersetCard 2).card = 6 * A.card := by
    rw [Finset.sum_congr rfl hQcard]
    simp [Finset.sum_const, mul_comm]
  have hsub : A.biUnion (fun L => (S.filter (fun p => p ∈ L)).powersetCard 2) ⊆ S.powersetCard 2 := by
    intro P hP
    simp only [Finset.mem_biUnion] at hP
    obtain ⟨L, -, hPL⟩ := hP
    simp only [Finset.mem_powersetCard] at hPL ⊢
    exact ⟨hPL.1.trans (Finset.filter_subset _ _), hPL.2⟩
  have h6 : 6 * A.card ≤ S.card.choose 2 := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_powersetCard] at h
    rw [Finset.card_biUnion hdisj, hsum] at h
    exact h
  have hchoose : S.card.choose 2 = S.card * (S.card - 1) / 2 := Nat.choose_two_right _
  have h12 : 12 * A.card ≤ S.card * (S.card - 1) := by omega
  have hmul : S.card * (S.card - 1) = S.card * S.card - S.card := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [← hmul]
  exact h12

