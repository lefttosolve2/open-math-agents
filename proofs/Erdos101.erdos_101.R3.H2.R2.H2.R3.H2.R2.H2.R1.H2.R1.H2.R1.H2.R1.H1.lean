import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-! Finite incidence counting for the bounded anchor multiplicity reduction. -/

open EuclideanGeometry Finset
open scoped Classical

namespace OMA.AnchorMultiplicity

lemma line_card_le_four {T : Finset ℝ²}
    (hNC : NonCollinearFor 5 (T : Set ℝ²)) (a b : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hlarge
  obtain ⟨F, hF, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤
    (T.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  have hFT : (F : Set ℝ²) ⊆ (T : Set ℝ²) :=
    fun p hp => (Finset.mem_filter.mp (hF hp)).1
  have hFL : (F : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) :=
    fun p hp => (Finset.mem_filter.mp (hF hp)).2
  have hline : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
    unfold Collinear
    rw [← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
    exact collinear_pair ℝ a b
  exact hNC F hFT F.finite_toSet (by simpa only [Set.ncard_coe_finset] using hcard) (hline.subset hFL)

lemma anchor_degree_sum {T B : Finset ℝ²}
    (hNC : NonCollinearFor 5 (T : Set ℝ²)) :
    (∑ p ∈ T, (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card) ≤
      4 * B.card ^ 2 := by
  have hswap := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := B.offDiag) (t := T) (fun ab p => p ∈ line[ℝ, ab.1, ab.2])
  calc
    (∑ p ∈ T, (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card) =
        ∑ ab ∈ B.offDiag, (T.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])).card := hswap.symm
    _ ≤ ∑ _ab ∈ B.offDiag, 4 := Finset.sum_le_sum (fun ab _ => line_card_le_four hNC ab.1 ab.2)
    _ = 4 * B.offDiag.card := by simp [mul_comm]
    _ ≤ 4 * B.card ^ 2 := by
      have hcard : B.offDiag.card ≤ B.card ^ 2 := by
        rw [Finset.offDiag_card, pow_two]
        exact Nat.sub_le _ _
      omega

lemma four_card {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

-- The disjoint-triples pencil argument is adapted from the R1 reduction by @ubuwaits.
lemma pencil_bound {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {p : ℝ²} (hp : p ∈ T) :
    (A.filter (fun L => p ∈ L)).card ≤ T.card := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (T.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    obtain ⟨⟨a, _, b, _, _, hLeq⟩, _⟩ := hA L hLA
    obtain ⟨⟨c, _, d, _, _, hMeq⟩, _⟩ := hA M hMA
    have heL : line[ℝ, p, q] = L := by
      have hqLmem := (Finset.mem_filter.mp hqL').2
      rw [← hLeq] at hpL hqLmem ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqLmem hqp.symm
    have heM : line[ℝ, p, q] = M := by
      have hqMmem := (Finset.mem_filter.mp hqM').2
      rw [← hMeq] at hpM hqMmem ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpM hqMmem hqp.symm
    exact hne (heL.symm.trans heM)
  have hcard (L) (hL : L ∈ pencil) : (others L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_card (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ T.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  have hbound : 3 * pencil.card ≤ T.card - 1 := by
    calc
      3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
        simp [Finset.sum_congr rfl hcard, mul_comm]
      _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (T.erase p).card := Finset.card_le_card hsub
      _ = T.card - 1 := Finset.card_erase_of_mem hp
  change pencil.card ≤ T.card
  omega

lemma high_degree_lines {T B : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hNC : NonCollinearFor 5 (T : Set ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) (K : ℕ) :
    K * (A.filter (fun L => ∃ p ∈ T, p ∈ L ∧
      K ≤ (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card)).card ≤
      4 * B.card ^ 2 * T.card := by
  let D := T.filter (fun p => K ≤ (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card)
  have hKD : K * D.card ≤ 4 * B.card ^ 2 := by
    calc
      K * D.card = ∑ _p ∈ D, K := by simp [mul_comm]
      _ ≤ ∑ p ∈ D, (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card :=
        Finset.sum_le_sum (fun p hp => (Finset.mem_filter.mp hp).2)
      _ ≤ ∑ p ∈ T, (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ ≤ 4 * B.card ^ 2 := anchor_degree_sum hNC
  have hcover : A.filter (fun L => ∃ p ∈ T, p ∈ L ∧
      K ≤ (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card) ⊆
      D.biUnion (fun p => A.filter (fun L => p ∈ L)) := by
    intro L hL
    obtain ⟨hLA, p, hpT, hpL, hdeg⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpT, hdeg⟩,
      Finset.mem_filter.mpr ⟨hLA, hpL⟩⟩
  have hcount : (A.filter (fun L => ∃ p ∈ T, p ∈ L ∧
      K ≤ (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card)).card ≤ D.card * T.card := by
    calc
      _ ≤ (D.biUnion (fun p => A.filter (fun L => p ∈ L))).card := Finset.card_le_card hcover
      _ ≤ ∑ p ∈ D, (A.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ D, T.card := Finset.sum_le_sum (fun p hp =>
        pencil_bound hA (Finset.mem_filter.mp hp).1)
      _ = D.card * T.card := by simp
  calc
    _ ≤ K * (D.card * T.card) := Nat.mul_le_mul_left K hcount
    _ = (K * D.card) * T.card := by ring
    _ ≤ (4 * B.card ^ 2) * T.card := Nat.mul_le_mul_right T.card hKD

end OMA.AnchorMultiplicity


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro T B A K hNC hA
  exact OMA.AnchorMultiplicity.high_degree_lines hNC hA K