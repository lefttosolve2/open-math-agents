import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3
import Mathlib

namespace OMAProof60796H3
open EuclideanGeometry
open scoped Classical

lemma same_line {S : Set ℝ²} {L M : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) (hM : M ∈ linesWithPointsFor 4 S) {p q : ℝ²}
    (hpL : p ∈ L) (hqL : q ∈ L) (hpM : p ∈ M) (hqM : q ∈ M) (hne : p ≠ q) : L = M := by
  have h1 : line[ℝ, p, q] = L := by
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hne
  have h2 : line[ℝ, p, q] = M := by
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hM
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpM hqM hne
  exact h1.symm.trans h2

lemma card4 {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  obtain ⟨_, h⟩ := hL
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x; simp only [Finset.coe_filter, Set.mem_setOf_eq, Set.mem_inter_iff, SetLike.mem_coe]; exact and_comm
  rw [← Set.ncard_coe_finset, he]
  exact h

theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3.H3 := by
  intro S _ A hA p hp
  have hdisj : ∀ L₁ ∈ A.filter (fun L => p ∈ L), ∀ L₂ ∈ A.filter (fun L => p ∈ L), L₁ ≠ L₂ →
      Disjoint ((S.filter (fun q => q ∈ L₁)).erase p) ((S.filter (fun q => q ∈ L₂)).erase p) := by
    intro L₁ h1 L₂ h2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_erase, Finset.mem_filter] at hx1 hx2
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    exact hne (same_line (hA L₁ h1'.1) (hA L₂ h2'.1) h1'.2 hx1.2.2 h2'.2 hx2.2.2 (Ne.symm hx1.1))
  have hsub : (A.filter (fun L => p ∈ L)).biUnion (fun L => (S.filter (fun q => q ∈ L)).erase p)
      ⊆ S.erase p := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter] at hx
    obtain ⟨L, _, hxp, hxS, _⟩ := hx
    exact Finset.mem_erase.mpr ⟨hxp, hxS⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion (fun x hx y hy hxy => hdisj x hx y hy hxy)] at hcard
  have h3 : ∀ L ∈ A.filter (fun L => p ∈ L), ((S.filter (fun q => q ∈ L)).erase p).card = 3 := by
    intro L hL
    have hL' := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hL'.2⟩), card4 (hA L hL'.1)]
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hp] at hcard
  have : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

end OMAProof60796H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3.H3 := OMAProof60796H3.main
