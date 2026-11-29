import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H1_R1
import Mathlib
namespace OMAProof97273H1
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


theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H1_R1.H1 := by
  intro S W q hWS hq hqW hW P X
  classical
  have hPL : ∀ L ∈ P, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ q ∈ L := by
    intro L hL
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL
    exact ⟨hW p hp, left_mem_affineSpan_pair ℝ q p⟩
  have hline : ∀ L ∈ P, ∀ s ∈ L, s ≠ q → line[ℝ, q, s] = L := fun L hL s hs hsq =>
    line_eq_of_two (hPL L hL).1 (hPL L hL).2 hs (Ne.symm hsq)
  let T : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun p => p ∈ L)).erase q
  have hT : ∀ L ∈ P, (T L).card = 3 := by
    intro L hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hq, (hPL L hL).2⟩), l4_four (hPL L hL).1]
  have hdisj : ∀ L ∈ P, ∀ L' ∈ P, L ≠ L' → Disjoint (T L) (T L') := by
    intro L hL L' hL' hne
    refine Finset.disjoint_left.mpr (fun s hs hs' => hne ?_)
    obtain ⟨hsq, hs1⟩ := Finset.mem_erase.mp hs
    obtain ⟨hsq', hs2⟩ := Finset.mem_erase.mp hs'
    rw [← hline L hL s (Finset.mem_filter.mp hs1).2 hsq, hline L' hL' s (Finset.mem_filter.mp hs2).2 hsq]
  have hWX : Disjoint W X := Finset.disjoint_left.mpr (fun s hsW hsX =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hsX).1).2 hsW)
  have hunion : W ∪ X = P.biUnion T := by
    ext s
    simp only [Finset.mem_union, Finset.mem_biUnion, X, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (hs | ⟨⟨hsS, hsW⟩, hsq, hP⟩)
      · refine ⟨line[ℝ, q, s], Finset.mem_image_of_mem _ hs, Finset.mem_erase.mpr
          ⟨fun h => hqW (h ▸ hs), Finset.mem_filter.mpr ⟨hWS hs, right_mem_affineSpan_pair ℝ q s⟩⟩⟩
      · exact ⟨line[ℝ, q, s], hP, Finset.mem_erase.mpr
          ⟨hsq, Finset.mem_filter.mpr ⟨hsS, right_mem_affineSpan_pair ℝ q s⟩⟩⟩
    · rintro ⟨L, hL, hs⟩
      obtain ⟨hsq, hs'⟩ := Finset.mem_erase.mp hs
      obtain ⟨hsS, hsL⟩ := Finset.mem_filter.mp hs'
      by_cases hsW : s ∈ W
      · exact Or.inl hsW
      · exact Or.inr ⟨⟨hsS, hsW⟩, hsq, by rw [hline L hL s hsL hsq]; exact hL⟩
  refine ⟨?_, ?_⟩
  · have h1 := Finset.card_union_of_disjoint hWX
    rw [hunion, Finset.card_biUnion (fun L hL L' hL' hne => hdisj L hL L' hL' hne),
      Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul] at h1
    omega
  · by_cases hex : ∃ L ∈ P, (W.filter (fun p => p ∈ L)).card = 3
    · exact Or.inr hex
    · left
      push_neg at hex
      have hle : ∀ L ∈ P, (W.filter (fun p => p ∈ L)).card ≤ 2 := by
        intro L hL
        have hsub : W.filter (fun p => p ∈ L) ⊆ T L := by
          intro p hp
          obtain ⟨hpW, hpL⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_erase.mpr ⟨fun h => hqW (h ▸ hpW), Finset.mem_filter.mpr ⟨hWS hpW, hpL⟩⟩
        have := Finset.card_le_card hsub
        rw [hT L hL] at this
        have := hex L hL
        omega
      have hsubW : W ⊆ P.biUnion (fun L => W.filter (fun p => p ∈ L)) := by
        intro p hp
        exact Finset.mem_biUnion.mpr ⟨line[ℝ, q, p], Finset.mem_image_of_mem _ hp,
          Finset.mem_filter.mpr ⟨hp, right_mem_affineSpan_pair ℝ q p⟩⟩
      calc W.card ≤ (P.biUnion (fun L => W.filter (fun p => p ∈ L))).card := Finset.card_le_card hsubW
        _ ≤ ∑ L ∈ P, (W.filter (fun p => p ∈ L)).card := Finset.card_biUnion_le
        _ ≤ ∑ _L ∈ P, 2 := Finset.sum_le_sum hle
        _ = 2 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end OMAProof97273H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H1_R1.H1 := OMAProof97273H1.main
