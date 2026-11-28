import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2

-- Reduction Erdos101.erdos_101.R1.H1.R2.H2.R1 of step Erdos101.erdos_101.R1.H1.R2.H2
-- Credit: @scott-cmd11
-- Uses the rainbow two-part projection bound from desk note #217203 (@ChristFollower873461).

/-!
# Sharp 1/16 density cutoff and target-part size split for rainbow curve capture

In any four-partite rainbow configuration `(W0, W1, W2, W3, B)` inside `S`:
1. Every line `L ∈ B` is uniquely determined by its unique points in any two disjoint
   parts `U, V`, so `|B| ≤ |U| * |V|` (`rainbow_pair_bound`, from note #217203).
2. Since `|W0| + |W1| + |W2| + |W3| ≤ |S|`, either `2(|W0| + |W1|) ≤ |S|` or
   `2(|W2| + |W3|) ≤ |S|`, which yields the sharp global bound `16 * |B| ≤ |S|^2`
   (`sixteen_mul_card_le_sq`).
3. Consequently, `R1.H1.R2.H2` holds vacuously for every `η > 1 / 16` (`N = 1`).

The remaining open range `0 < η ≤ 1 / 16` is split by the relative size of the target
part `W0`:
- `H1`: large target part (`|S| ≤ 4 * |W0|`),
- `H2`: small target part (`4 * |W0| < |S|`).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Rainbow curve capture for `0 < η ≤ 1 / 16` when the target part `W0` has at least
one quarter of all points (`|S| ≤ 4 * |W0|`). -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 16 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      S.card ≤ 4 * W0.card →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Rainbow curve capture for `0 < η ≤ 1 / 16` when the target part `W0` has strictly
fewer than one quarter of all points (`4 * |W0| < |S|`). -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 16 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      4 * W0.card < S.card →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Two-part rainbow projection bound (`|B| ≤ |U| * |V|`), from desk note #217203. -/
lemma rainbow_pair_bound {S U V : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hUV : Disjoint U V)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧
      (V.filter (fun p => p ∈ L)).card = 1) :
    B.card ≤ U.card * V.card := by
  let lines := (U ×ˢ V).image fun pq => line[ℝ, pq.1, pq.2]
  have hsub : B ⊆ lines := by
    intro L hL
    obtain ⟨hfour, hu, hv⟩ := hB L hL
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (U.filter (fun p => p ∈ L)).card)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (V.filter (fun p => p ∈ L)).card)
    obtain ⟨hpU, hpL⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqV, hqL⟩ := Finset.mem_filter.mp hq
    have hne : p ≠ q := fun he => Finset.disjoint_left.mp hUV hpU (he ▸ hqV)
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hpU, hqV⟩,
      OMA.R_Erdos101_erdos_101_R1.line_through hfour hpL hqL hne⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_product ..))

/-- Sharp global line cap `16 * |B| ≤ |S|^2` for any four-partite rainbow family. -/
lemma sixteen_mul_card_le_sq {S W0 W1 W2 W3 : Finset ℝ²}
    {B : Finset (AffineSubspace ℝ ℝ²)}
    (hW0 : W0 ⊆ S) (hW1 : W1 ⊆ S) (hW2 : W2 ⊆ S) (hW3 : W3 ⊆ S)
    (hd01 : Disjoint W0 W1) (hd02 : Disjoint W0 W2) (hd03 : Disjoint W0 W3)
    (hd12 : Disjoint W1 W2) (hd13 : Disjoint W1 W3) (hd23 : Disjoint W2 W3)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (W0.filter (fun p => p ∈ L)).card = 1 ∧
      (W1.filter (fun p => p ∈ L)).card = 1 ∧
      (W2.filter (fun p => p ∈ L)).card = 1 ∧
      (W3.filter (fun p => p ∈ L)).card = 1) :
    16 * B.card ≤ S.card ^ 2 := by
  have h01 : B.card ≤ W0.card * W1.card :=
    rainbow_pair_bound hd01 (fun L hL => ⟨(hB L hL).1, (hB L hL).2.1, (hB L hL).2.2.1⟩)
  have h23 : B.card ≤ W2.card * W3.card :=
    rainbow_pair_bound hd23 (fun L hL => ⟨(hB L hL).1, (hB L hL).2.2.2.1, (hB L hL).2.2.2.2⟩)
  have hdisj01_23 : Disjoint (W0 ∪ W1) (W2 ∪ W3) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hd02, hd03⟩, ⟨hd12, hd13⟩⟩
  have hsub : (W0 ∪ W1) ∪ (W2 ∪ W3) ⊆ S :=
    Finset.union_subset (Finset.union_subset hW0 hW1) (Finset.union_subset hW2 hW3)
  have hsum : (W0.card + W1.card) + (W2.card + W3.card) ≤ S.card := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj01_23,
      Finset.card_union_of_disjoint hd01,
      Finset.card_union_of_disjoint hd23] at hcard
    exact hcard
  have ham01 : 4 * B.card ≤ (W0.card + W1.card) ^ 2 := by
    have h4 : 4 * (W0.card * W1.card) ≤ (W0.card + W1.card) ^ 2 := by
      zify; nlinarith [sq_nonneg ((W0.card : ℤ) - (W1.card : ℤ))]
    exact (Nat.mul_le_mul_left 4 h01).trans h4
  have ham23 : 4 * B.card ≤ (W2.card + W3.card) ^ 2 := by
    have h4 : 4 * (W2.card * W3.card) ≤ (W2.card + W3.card) ^ 2 := by
      zify; nlinarith [sq_nonneg ((W2.card : ℤ) - (W3.card : ℤ))]
    exact (Nat.mul_le_mul_left 4 h23).trans h4
  by_cases hhalf : 2 * (W0.card + W1.card) ≤ S.card
  · have hsq : (2 * (W0.card + W1.card)) ^ 2 ≤ S.card ^ 2 := Nat.pow_le_pow_left hhalf 2
    nlinarith
  · have hhalf' : 2 * (W2.card + W3.card) ≤ S.card := by omega
    have hsq : (2 * (W2.card + W3.card)) ^ 2 ≤ S.card ^ 2 := Nat.pow_le_pow_left hhalf' 2
    nlinarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2.H2 := by
  intro hbig hsmall η hη
  by_cases hcap : η ≤ 1 / 16
  · obtain ⟨d₁, c₁, hc₁, N₁, h1⟩ := hbig η hη hcap
    obtain ⟨d₂, c₂, hc₂, N₂, h2⟩ := hsmall η hη hcap
    refine ⟨max d₁ d₂, min c₁ c₂, lt_min hc₁ hc₂, max N₁ N₂, ?_⟩
    intro S W0 W1 W2 W3 hN hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23
      hnc hw0 hw1 hw2 hw3 B hBcard hB hdeg
    by_cases hlarge : S.card ≤ 4 * W0.card
    · obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
        h1 S W0 W1 W2 W3 (le_trans (le_max_left _ _) hN)
          hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23 hnc hlarge hw0 hw1 hw2 hw3 B hBcard hB hdeg
      refine ⟨F, hFne, hFdeg.trans (le_max_left _ _), ?_⟩
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) hFcap
    · obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
        h2 S W0 W1 W2 W3 (le_trans (le_max_right _ _) hN)
          hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23 hnc (lt_of_not_ge hlarge)
          hw0 hw1 hw2 hw3 B hBcard hB hdeg
      refine ⟨F, hFne, hFdeg.trans (le_max_right _ _), ?_⟩
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)) hFcap
  · refine ⟨1, 1, zero_lt_one, 1, ?_⟩
    intro S W0 W1 W2 W3 hN hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23
      _ _ _ _ _ B hBcard hB _
    exfalso
    have h16 : (16 : ℝ) * (B.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      exact_mod_cast sixteen_mul_card_le_sq hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23 hB
    have hSpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by
      have : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hN
      positivity
    have hgt : (1 : ℝ) / 16 < η := lt_of_not_ge hcap
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1
