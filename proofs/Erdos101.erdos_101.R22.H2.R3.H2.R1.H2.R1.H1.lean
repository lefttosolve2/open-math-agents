import OMAReductions.R_Erdos101_erdos_101_R22_H2_R3_H2_R1_H2_R1
import Mathlib
namespace OMAProof104372H1
open EuclideanGeometry
open scoped Classical
lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩
lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, -, b, -, -, he⟩ := l4_det hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq


theorem main : OMA.R_Erdos101_erdos_101_R22_H2_R3_H2_R1_H2_R1.H1 := by
  intro T f a b c hab hbc E
  have ex : ∀ L ∈ {L ∈ linesWithPointsFor 4 (T : Set ℝ²) |
      (∃ p ∈ T, p ∈ L ∧ f p < a) ∧
      (∃ p ∈ T, p ∈ L ∧ a ≤ f p ∧ f p < b) ∧
      (∃ p ∈ T, p ∈ L ∧ b ≤ f p ∧ f p < c) ∧
      (∃ p ∈ T, p ∈ L ∧ c ≤ f p)}, ∃ e ∈ E, line[ℝ, e.1, e.2] = L := by
    rintro L ⟨hL, ⟨p, hpT, hpL, hp⟩, ⟨r, hrT, hrL, hr1, hr2⟩, ⟨s, hsT, hsL, hs1, hs2⟩,
      ⟨q, hqT, hqL, hq⟩⟩
    have hpq : p ≠ q := fun h => by rw [h] at hp; linarith
    have hline : line[ℝ, p, q] = L := line_eq_of_two hL hpL hqL hpq
    refine ⟨(p, q), ?_, hline⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpT, hqT⟩, hp, hq,
      ⟨r, hrT, by rw [hline]; exact hrL, hr1, hr2⟩, ⟨s, hsT, by rw [hline]; exact hsL, hs1, hs2⟩⟩
  choose! g hgE hgl using ex
  have h := Set.ncard_le_ncard_of_injOn g (fun L hL => Finset.mem_coe.mpr (hgE L hL))
    (fun L hL L' hL' he => by rw [← hgl L hL, ← hgl L' hL', he]) E.finite_toSet
  rw [Set.ncard_coe_finset] at h
  exact_mod_cast h

end OMAProof104372H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R3_H2_R1_H2_R1.H1 := OMAProof104372H1.main
