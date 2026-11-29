import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos101_Up75891_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1.H1 := by
  intro S W0 W1 B hdisj hB
  let N1 : ℝ² → Finset ℝ² := fun x => W1.filter (fun p => ∃ L ∈ B, p ∈ L ∧ x ∈ L)
  have hcard_eq : ∀ x ∈ W0, (B.filter (fun L => x ∈ L)).card = (N1 x).card := by
    intro x hxW0
    have huniq_p : ∀ L ∈ B, ∃! p, p ∈ W1 ∧ p ∈ L := by
      intro L hL
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hB L hL).2.2
      refine ⟨p, ?_, ?_⟩
      · have hmem : p ∈ W1.filter (fun q => q ∈ L) := by rw [hp]; exact Finset.mem_singleton_self p
        exact Finset.mem_filter.mp hmem
      · intro q hq
        have hmem : q ∈ W1.filter (fun r => r ∈ L) := Finset.mem_filter.mpr hq
        rw [hp] at hmem
        exact Finset.mem_singleton.mp hmem
    have hex_p : ∀ L : AffineSubspace ℝ ℝ², L ∈ B.filter (fun L => x ∈ L) → ∃ p ∈ W1, p ∈ L := by
      intro L hL
      obtain ⟨p, hp, _⟩ := huniq_p L (Finset.mem_filter.mp hL).1
      exact ⟨p, hp.1, hp.2⟩
    let φ : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
      if h : L ∈ B.filter (fun L => x ∈ L) then (hex_p L h).choose else x
    have hφ_prop : ∀ L (h : L ∈ B.filter (fun L => x ∈ L)), φ L ∈ W1 ∧ φ L ∈ L := by
      intro L h
      dsimp only [φ]; rw [dif_pos h]
      exact (hex_p L h).choose_spec
    apply Finset.card_bij (fun L _ => φ L)
    · intro L hL
      have hp := hφ_prop L hL
      rcases Finset.mem_filter.mp hL with ⟨hLB, hxL⟩
      exact Finset.mem_filter.mpr ⟨hp.1, L, hLB, hp.2, hxL⟩
    · intro L1 hL1 L2 hL2 heq
      have hp1 := hφ_prop L1 hL1
      have hp2 := hφ_prop L2 hL2
      rcases Finset.mem_filter.mp hL1 with ⟨hL1B, hxL1⟩
      rcases Finset.mem_filter.mp hL2 with ⟨hL2B, hxL2⟩
      have hne : x ≠ φ L1 := fun h => Finset.disjoint_left.mp hdisj hxW0 (h ▸ hp1.1)
      have he1 : line[ℝ, x, φ L1] = L1 := line_through (hB L1 hL1B).1 hxL1 hp1.2 hne
      have he2 : line[ℝ, x, φ L1] = L2 := line_through (hB L2 hL2B).1 hxL2 (heq ▸ hp2.2) hne
      exact he1.symm.trans he2
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpW1, L, hLB, hpL, hxL⟩
      have hL_in : L ∈ B.filter (fun L => x ∈ L) := Finset.mem_filter.mpr ⟨hLB, hxL⟩
      refine ⟨L, hL_in, ?_⟩
      have hp_φ := hφ_prop L hL_in
      obtain ⟨q, _, hq_u⟩ := huniq_p L hLB
      exact (hq_u (φ L) hp_φ).trans (hq_u p ⟨hpW1, hpL⟩).symm
  have hsum_deg : ∑ x ∈ W0, (N1 x).card = B.card := by
    calc ∑ x ∈ W0, (N1 x).card
        = ∑ x ∈ W0, (B.filter (fun L => x ∈ L)).card :=
            Finset.sum_congr rfl fun x hx => (hcard_eq x hx).symm
      _ = ∑ x ∈ W0, ∑ L ∈ B, if x ∈ L then 1 else 0 := by
            apply Finset.sum_congr rfl; intro x _
            exact Finset.card_filter _ _
      _ = ∑ L ∈ B, ∑ x ∈ W0, if x ∈ L then 1 else 0 := Finset.sum_comm
      _ = ∑ L ∈ B, (W0.filter (fun x => x ∈ L)).card := by
            apply Finset.sum_congr rfl; intro L _
            exact (Finset.card_filter _ _).symm
      _ = ∑ _L ∈ B, 1 := Finset.sum_congr rfl fun L hL => (hB L hL).2.1
      _ = B.card := by simp
  have hsum_off : ∑ x ∈ W0, (N1 x).offDiag.card =
      ∑ pq ∈ W1.offDiag,
        (W0.filter (fun x =>
          (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L))).card := by
    have hinner : ∀ x ∈ W0,
        (N1 x).offDiag.card =
          ∑ pq ∈ W1.offDiag, if (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L) then 1 else 0 := by
      intro x _
      rw [← Finset.card_filter]
      congr 1
      ext pq
      simp only [Finset.mem_offDiag, Finset.mem_filter, N1]
      tauto
    calc ∑ x ∈ W0, (N1 x).offDiag.card
        = ∑ x ∈ W0, ∑ pq ∈ W1.offDiag,
            if (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L) then 1 else 0 :=
            Finset.sum_congr rfl hinner
      _ = ∑ pq ∈ W1.offDiag, ∑ x ∈ W0,
            if (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L) then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ pq ∈ W1.offDiag,
            (W0.filter (fun x =>
              (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L))).card := by
            apply Finset.sum_congr rfl; intro pq _
            exact (Finset.card_filter _ _).symm
  have hsq : ∀ x ∈ W0, (B.filter (fun L => x ∈ L)).card ^ 2 = (N1 x).card + (N1 x).offDiag.card := by
    intro x hx
    rw [hcard_eq x hx, Finset.offDiag_card, sq]
    have hle : (N1 x).card ≤ (N1 x).card * (N1 x).card := Nat.le_mul_self _
    omega
  calc B.card + ∑ pq ∈ W1.offDiag,
          (W0.filter (fun x =>
            (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L))).card
      = (∑ x ∈ W0, (N1 x).card) + ∑ x ∈ W0, (N1 x).offDiag.card := by rw [hsum_deg, hsum_off]
    _ = ∑ x ∈ W0, ((N1 x).card + (N1 x).offDiag.card) := (Finset.sum_add_distrib).symm
    _ = ∑ x ∈ W0, (B.filter (fun L => x ∈ L)).card ^ 2 :=
          Finset.sum_congr rfl fun x hx => (hsq x hx).symm

end OMA.Proof_Erdos101_Up75891_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1.H1 :=
  OMA.Proof_Erdos101_Up75891_H1.solution_aux
