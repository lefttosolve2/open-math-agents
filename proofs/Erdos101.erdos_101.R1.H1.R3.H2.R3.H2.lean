import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R3.H2.R3.H2

Double-count four-point-line incidences between `W` and `S' = S \ {q1, q2, q3}`: each `p ∈ W`
has at least `3 * η * |S| - 3` neighbors in `S'`, so maximizing over `q4 ∈ S'` yields
`(3 * η * |S| - 3) * |W| ≤ |W4| * |S|`.

Credit: @DPS0340
-/

namespace ProofR1H1R3H2R3H2

open EuclideanGeometry
open scoped Classical

theorem h2 : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3.H2 := by
  intro η _ S W hW1 hWS q1 q2 q3 hq1W hq2W hq3W hnb
  let Q : Finset ℝ² := {q1, q2, q3}
  let S' : Finset ℝ² := S \ Q
  have hWS' : W ⊆ S' := by
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨hWS hp, ?_⟩
    simp only [Q, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact hq1W hp
    · exact hq2W hp
    · exact hq3W hp
  have hS'ne : S'.Nonempty := (Finset.card_pos.mp (by omega)).mono hWS'
  let rel : ℝ² → ℝ² → Prop := fun p r =>
    r ≠ p ∧ line[ℝ, p, r] ∈ linesWithPointsFor 4 (S : Set ℝ²)
  have hdeg : ∀ p ∈ W, 3 * η * (S.card : ℝ) - 3 ≤ ((S'.filter (fun r => rel p r)).card : ℝ) := by
    intro p hp
    let Np := S.filter (fun r => rel p r)
    have hsub : Np ⊆ S'.filter (fun r => rel p r) ∪ Q := by
      intro r hr
      obtain ⟨hrS, hrel⟩ := Finset.mem_filter.mp hr
      by_cases hrQ : r ∈ Q
      · exact Finset.mem_union_right _ hrQ
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hrS, hrQ⟩, hrel⟩)
    have hQ3 : Q.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    have hnat : Np.card ≤ (S'.filter (fun r => rel p r)).card + 3 :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hQ3 _))
    have hreal : (Np.card : ℝ) ≤ ((S'.filter (fun r => rel p r)).card : ℝ) + 3 := by
      exact_mod_cast hnat
    linarith [hnb p hp]
  have hbc : ∑ p ∈ W, (S'.filter (fun r => rel p r)).card =
      ∑ r ∈ S', (W.filter (fun p => rel p r)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
  obtain ⟨q4, hq4S', hq4max⟩ :=
    Finset.exists_max_image S' (fun r => (W.filter (fun p => rel p r)).card) hS'ne
  obtain ⟨hq4S, hq4Q⟩ := Finset.mem_sdiff.mp hq4S'
  have hq4ne : q4 ≠ q1 ∧ q4 ≠ q2 ∧ q4 ≠ q3 := by
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq4Q
    exact ⟨fun h => hq4Q (Or.inl h), fun h => hq4Q (Or.inr (Or.inl h)),
      fun h => hq4Q (Or.inr (Or.inr h))⟩
  have hfilter_eq : W.filter (fun p => rel p q4) =
      W.filter (fun p => p ≠ q4 ∧ line[ℝ, q4, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) := by
    refine Finset.filter_congr fun p _ => ?_
    simp only [rel, ne_comm, Set.pair_comm]
  have hupper_nat : ∑ p ∈ W, (S'.filter (fun r => rel p r)).card ≤
      (W.filter (fun p => p ≠ q4 ∧ line[ℝ, q4, p] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card * S.card := by
    rw [hbc, ← hfilter_eq]
    calc ∑ r ∈ S', (W.filter (fun p => rel p r)).card
        ≤ ∑ _r ∈ S', (W.filter (fun p => rel p q4)).card := Finset.sum_le_sum fun r hr => hq4max r hr
      _ = (W.filter (fun p => rel p q4)).card * S'.card := by simp [mul_comm]
      _ ≤ (W.filter (fun p => rel p q4)).card * S.card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset)
  have hlower : (3 * η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤
      ∑ p ∈ W, ((S'.filter (fun r => rel p r)).card : ℝ) := by
    calc (3 * η * (S.card : ℝ) - 3) * (W.card : ℝ)
        = ∑ _p ∈ W, (3 * η * (S.card : ℝ) - 3) := by simp; ring
      _ ≤ ∑ p ∈ W, ((S'.filter (fun r => rel p r)).card : ℝ) := Finset.sum_le_sum hdeg
  have hupperR : (∑ p ∈ W, ((S'.filter (fun r => rel p r)).card : ℝ)) ≤
      ((W.filter (fun p => p ≠ q4 ∧ line[ℝ, q4, p] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) *
        (S.card : ℝ) := by
    exact_mod_cast hupper_nat
  exact ⟨q4, hq4S, hq4ne.1, hq4ne.2.1, hq4ne.2.2, hlower.trans hupperR⟩

end ProofR1H1R3H2R3H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3.H2 :=
  ProofR1H1R3H2R3H2.h2
