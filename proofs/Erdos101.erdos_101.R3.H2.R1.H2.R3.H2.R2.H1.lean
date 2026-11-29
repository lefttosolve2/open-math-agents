import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R2
-- Credit: @trnorga (skeleton), @mattalldianhr and @ubuwaits (pair-count route and helpers, notes 270893 / 271012)
-- H1 := for every finite S and every family A of four-point lines of S, 12 * |A| <= |S| * |S| - |S|.
-- Proof: the incidence count sum_p r_p = 4 * |A| together with the pencil bound 3 * r_p <= |S| - 1.

open Finset EuclideanGeometry
open scoped Classical

namespace OMAPairCount

/-- A four-point line of `S` carries exactly four points of `S`. -/
lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

/-- Two distinct points of a line determine that line. -/
lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Distinct lines through a point of `S` use disjoint triples among the other points of `S`. -/
lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pencil : Finset (AffineSubspace ℝ ℝ²) := A.filter (fun L => p ∈ L)
  let others : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
  have hpd : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    refine Finset.disjoint_left.mpr fun q hqL hqM => ?_
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    obtain ⟨_, hqM'⟩ := Finset.mem_erase.mp hqM
    have hqL'' : q ∈ L := (Finset.mem_filter.mp hqL').2
    have hqM'' : q ∈ M := (Finset.mem_filter.mp hqM').2
    exact hne ((line_through (hA L hLA) hpL hqL'' hqp.symm).symm.trans
      (line_through (hA M hMA) hpM hqM'' hqp.symm))
  have hcard : ∀ L ∈ pencil, (others L).card = 3 := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    have hpmem : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
    rw [Finset.card_erase_of_mem hpmem, four_points (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, hL, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqS).1⟩
  show 3 * pencil.card ≤ S.card - 1
  calc 3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
        rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hpd).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp

/-- The incidences between `S` and `A` number four per line of `A`. -/
lemma incidence_sum (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card := by
  have hstep : ∀ p : ℝ², (A.filter (fun L => p ∈ L)).card = ∑ L ∈ A, (if p ∈ L then (1 : ℕ) else 0) :=
    fun p => Finset.card_filter ..
  calc ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card
      = ∑ p ∈ S, ∑ L ∈ A, (if p ∈ L then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl fun p _ => hstep p
    _ = ∑ L ∈ A, ∑ p ∈ S, (if p ∈ L then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card :=
        Finset.sum_congr rfl fun L _ => (Finset.card_filter (s := S) (p := fun p => p ∈ L)).symm
    _ = ∑ L ∈ A, 4 := Finset.sum_congr rfl fun L hL => four_points (hA L hL)
    _ = 4 * A.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

end OMAPairCount

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2.H1 := by
  intro S A hA
  have hinc := OMAPairCount.incidence_sum S A hA
  have hb : ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 :=
    fun p hp => OMAPairCount.pencil_bound hA hp
  have hmul : 3 * (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card) ≤ S.card * (S.card - 1) := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ ∑ p ∈ S, (S.card - 1) :=
          Finset.sum_le_sum fun p hp => hb p hp
      _ = S.card * (S.card - 1) := by simp
  rw [hinc] at hmul
  have h12 : 3 * (4 * A.card) = 12 * A.card := by ring
  rw [h12] at hmul
  rw [Nat.mul_sub_left_distrib] at hmul
  simpa using hmul
