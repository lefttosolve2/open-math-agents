import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R3.H1`

Every line of `L4` that meets `B` contains some `b ∈ B` and at least two points of `T`, so it
contains a point `q ∈ T` with `q ≠ b`. The line is then `line[ℝ, b, q]`, so the filtered
family injects into the image of `B ×ˢ T` under `(b, q) ↦ line[ℝ, b, q]`.
-/

namespace OMAProofR1H2R3H2R1H2R3H1

open EuclideanGeometry
open scoped Classical

lemma line_through {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma exists_two {X : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : ((L : Set ℝ²) ∩ X).ncard = 4) :
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ p ∈ L ∧ q ∈ L := by
  have hfin : ((L : Set ℝ²) ∩ X).Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff hfin).mp (by omega)
  exact ⟨a, ha.2, b, hb.2, hab, ha.1, hb.1⟩

theorem mainH1 : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3.H1 := by
  intro T B L4 hL4
  have hsub : L4.filter (fun L => ∃ b ∈ B, b ∈ L) ⊆
      (B ×ˢ T).image (fun pq => line[ℝ, pq.1, pq.2]) := by
    intro L hL
    obtain ⟨hL', b, hbB, hbL⟩ := Finset.mem_filter.mp hL
    have hL4' := hL4 L hL'
    obtain ⟨p, hpT, q, hqT, hpq, hpL, hqL⟩ := exists_two hL4'.2
    by_cases hpb : p = b
    · subst hpb
      exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hbB, hqT⟩,
        line_through hL4' hpL hqL hpq⟩
    · exact Finset.mem_image.mpr ⟨(b, p), Finset.mem_product.mpr ⟨hbB, hpT⟩,
        line_through hL4' hbL hpL (Ne.symm hpb)⟩
  calc (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card
        ≤ ((B ×ˢ T).image (fun pq => line[ℝ, pq.1, pq.2])).card := Finset.card_le_card hsub
    _ ≤ (B ×ˢ T).card := Finset.card_image_le
    _ = B.card * T.card := Finset.card_product _ _

end OMAProofR1H2R3H2R1H2R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3.H1 := OMAProofR1H2R3H2R1H2R3H1.mainH1
