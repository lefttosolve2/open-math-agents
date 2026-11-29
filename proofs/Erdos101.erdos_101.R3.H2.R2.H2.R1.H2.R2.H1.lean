import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2.H1
-- Credit: @dogaozden

open EuclideanGeometry SimpleGraph
open OMA.R_Erdos101_erdos_101_R3_H2_R2 (four_finite clean_bound)
open scoped Classical
open Finset
open MvPolynomial
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2.H1 := by
  intro S A hA
  classical
  have key : ∀ (p q : EuclideanSpace ℝ (Fin 2)), p ≠ q → ∀ (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      L ∈ EuclideanGeometry.linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) →
      p ∈ L → q ∈ L → line[ℝ, p, q] = L := by
    intro p q hpq L hL hpL hqL
    simp only [EuclideanGeometry.linesWithPointsFor, Set.mem_setOf_eq, Set.mem_sep_iff] at hL
    obtain ⟨⟨a, -, b, -, hab, rfl⟩, -⟩ := hL
    have hle : line[ℝ, p, q] ≤ line[ℝ, a, b] := affineSpan_pair_le_of_mem_of_mem hpL hqL
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]
  have c4 : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have h := hA L hL
    simp only [EuclideanGeometry.linesWithPointsFor, Set.mem_setOf_eq, Set.mem_sep_iff] at h
    rw [← h.2, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [and_comm]
  have hsub : A.biUnion (fun L => (S.filter (fun p => p ∈ L)).offDiag) ⊆ S.offDiag := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    obtain ⟨L, -, h1, h2, h3⟩ := hx
    exact ⟨h1.1, h2.1, h3⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion (by
      intro L₁ h1 L₂ h2 hne
      show Disjoint (S.filter (fun p => p ∈ L₁)).offDiag (S.filter (fun p => p ∈ L₂)).offDiag
      rw [Finset.disjoint_left]
      rintro ⟨p, q⟩ hx hy
      simp only [Finset.mem_offDiag, Finset.mem_filter] at hx hy
      exact hne ((key p q hx.2.2 L₁ (hA L₁ h1) hx.1.2 hx.2.1.2).symm.trans
        (key p q hx.2.2 L₂ (hA L₂ h2) hy.1.2 hy.2.1.2)))] at hc
  have hs : ∑ L ∈ A, (S.filter (fun p => p ∈ L)).offDiag.card = ∑ _L ∈ A, 12 :=
    Finset.sum_congr rfl (fun L hL => by rw [Finset.offDiag_card, c4 L hL])
  rw [hs, Finset.sum_const, smul_eq_mul, Finset.offDiag_card] at hc
  exact (mul_comm 12 A.card).trans_le hc
