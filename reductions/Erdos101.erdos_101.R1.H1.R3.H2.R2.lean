import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3

-- Reduction Erdos101.erdos_101.R1.H1.R3.H2.R2 of step Erdos101.erdos_101.R1.H1.R3.H2
-- Credit: @scott-cmd11

/-!
# Disjoint-ray 1/3 density cutoff, web transversality, and ray-occupancy split

In any focal-triangle three-web configuration `(S, W, q1, q2, q3)` of `R1.H1.R3.H2`:
1. Every ray `L ∈ P1 = W.image (fun p => line[ℝ, q1, p])` is a four-point line of `S`
   containing `q1`, so `(S.filter (· ∈ L)).erase q1` has size `3`. Any two distinct rays
   in `P1` meet only at `q1`, so these triples are pairwise disjoint subsets of `S.erase q1`,
   proving `3 * P1.card ≤ S.card - 1` (`three_mul_pencil_le`).
2. Consequently, `R1.H1.R3.H2` holds vacuously for every `η ≥ 1 / 3` (`N = 1`).
3. We also prove planar three-web transversality (`web_card_le_prod`): the map
   `p ↦ (line[ℝ, q1, p], line[ℝ, q2, p])` is injective on `W`, so `|W| ≤ |P1| * |P2|`.

The remaining open range `0 < η < 1 / 3` is split by the average `W`-occupancy per `q1`-ray:
- `H1`: sparse-ray regime (`|W| ≤ 2 * |P1|`),
- `H2`: saturated-ray regime (`2 * |P1| < |W|`).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Focal-triangle three-web curve capture for `0 < η < 1 / 3` in the sparse-ray regime
(`|W| ≤ 2 * |P1|`). -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W.card →
      ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P1 := W.image (fun p => line[ℝ, q1, p])
        let P2 := W.image (fun p => line[ℝ, q2, p])
        let P3 := W.image (fun p => line[ℝ, q3, p])
        Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
        η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
        (∀ L ∈ P1, (W.filter (fun p => line[ℝ, q1, p] = L)).card ≤ 3) →
        (∀ L ∈ P2, (W.filter (fun p => line[ℝ, q2, p] = L)).card ≤ 3) →
        (∀ L ∈ P3, (W.filter (fun p => line[ℝ, q3, p] = L)).card ≤ 3) →
        W.card ≤ 2 * P1.card →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Focal-triangle three-web curve capture for `0 < η < 1 / 3` in the saturated-ray regime
(`2 * |P1| < |W|`). -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W.card →
      ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P1 := W.image (fun p => line[ℝ, q1, p])
        let P2 := W.image (fun p => line[ℝ, q2, p])
        let P3 := W.image (fun p => line[ℝ, q3, p])
        Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
        η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
        (∀ L ∈ P1, (W.filter (fun p => line[ℝ, q1, p] = L)).card ≤ 3) →
        (∀ L ∈ P2, (W.filter (fun p => line[ℝ, q2, p] = L)).card ≤ 3) →
        (∀ L ∈ P3, (W.filter (fun p => line[ℝ, q3, p] = L)).card ≤ 3) →
        2 * P1.card < W.card →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Distinct four-point lines through a common focal vertex `q1 ∈ S` carry pairwise
disjoint three-point sets in `S.erase q1`, forcing `3 * |P1| ≤ |S| - 1`. -/
lemma three_mul_pencil_le {S W : Finset ℝ²} {q1 : ℝ²}
    (hq1 : q1 ∈ S)
    (hlines : ∀ p ∈ W, line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    3 * (W.image (fun p => line[ℝ, q1, p])).card ≤ S.card - 1 := by
  let P1 := W.image (fun p => line[ℝ, q1, p])
  let fiber (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := (S.filter (fun x => x ∈ L)).erase q1
  have hmem_four : ∀ L ∈ P1, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro L hL
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL
    exact hlines p hp
  have hq1_mem : ∀ L ∈ P1, q1 ∈ L := by
    intro L hL
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hL
    exact left_mem_affineSpan_pair ℝ q1 p
  have hcard : ∀ L ∈ P1, (fiber L).card = 3 := by
    intro L hL
    have h4 : (S.filter (fun x => x ∈ L)).card = 4 := by
      have he : ((S.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
        ext x
        simp [and_comm]
      rw [← Set.ncard_coe_finset, he]
      exact (hmem_four L hL).2
    have hq1f : q1 ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hq1, hq1_mem L hL⟩
    dsimp [fiber]
    rw [Finset.card_erase_of_mem hq1f, h4]
  have hdisj : Set.PairwiseDisjoint (P1 : Set (AffineSubspace ℝ ℝ²)) fiber := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hx₁' := Finset.mem_erase.mp hx₁
    have hx₂' := Finset.mem_erase.mp hx₂
    have hxne : x ≠ q1 := hx₁'.1
    have hxL₁ : x ∈ L₁ := (Finset.mem_filter.mp hx₁'.2).2
    have hxL₂ : x ∈ L₂ := (Finset.mem_filter.mp hx₂'.2).2
    have h1 := OMA.R_Erdos101_erdos_101_R1.line_through
      (hmem_four L₁ hL₁) (hq1_mem L₁ hL₁) hxL₁ hxne.symm
    have h2 := OMA.R_Erdos101_erdos_101_R1.line_through
      (hmem_four L₂ hL₂) (hq1_mem L₂ hL₂) hxL₂ hxne.symm
    exact hne (h1.symm.trans h2)
  have hsub : P1.biUnion fiber ⊆ S.erase q1 := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    have hx' := Finset.mem_erase.mp hxL
    exact Finset.mem_erase.mpr ⟨hx'.1, (Finset.mem_filter.mp hx'.2).1⟩
  have hbi : (P1.biUnion fiber).card = 3 * P1.card := by
    rw [Finset.card_biUnion hdisj]
    calc ∑ L ∈ P1, (fiber L).card = ∑ _L ∈ P1, 3 := Finset.sum_congr rfl hcard
      _ = 3 * P1.card := by simp [Finset.sum_const, mul_comm]
  have hle := Finset.card_le_card hsub
  rw [hbi, Finset.card_erase_of_mem hq1] at hle
  exact hle

/-- Planar three-web transversality: avoiding `line[ℝ, q1, q2]` makes
`p ↦ (line[ℝ, q1, p], line[ℝ, q2, p])` injective on `W`, so `|W| ≤ |P1| * |P2|`. -/
lemma web_card_le_prod {S W : Finset ℝ²} {q1 q2 : ℝ²}
    (hq1_ne_q2 : q1 ≠ q2)
    (hlines : ∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧
      line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    W.card ≤ (W.image (fun p => line[ℝ, q1, p])).card *
      (W.image (fun p => line[ℝ, q2, p])).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p => (line[ℝ, q1, p], line[ℝ, q2, p]))
  · intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  · intro p hp p' hp' heq
    have h1 : line[ℝ, q1, p] = line[ℝ, q1, p'] := (Prod.mk.inj heq).1
    have h2 : line[ℝ, q2, p] = line[ℝ, q2, p'] := (Prod.mk.inj heq).2
    by_contra hne
    have hp_off : p ∉ line[ℝ, q1, q2] := (hlines p hp).1
    have hL1 : line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) := (hlines p hp).2.1
    have hL2 : line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) := (hlines p hp).2.2
    have hp'_L1 : p' ∈ line[ℝ, q1, p] := h1 ▸ right_mem_affineSpan_pair ℝ q1 p'
    have hp'_L2 : p' ∈ line[ℝ, q2, p] := h2 ▸ right_mem_affineSpan_pair ℝ q2 p'
    have he1 := OMA.R_Erdos101_erdos_101_R1.line_through hL1
      (right_mem_affineSpan_pair ℝ q1 p) hp'_L1 hne
    have he2 := OMA.R_Erdos101_erdos_101_R1.line_through hL2
      (right_mem_affineSpan_pair ℝ q2 p) hp'_L2 hne
    have hsame : line[ℝ, q1, p] = line[ℝ, q2, p] := he1.symm.trans he2
    have hq2_in : q2 ∈ line[ℝ, q1, p] := hsame ▸ left_mem_affineSpan_pair ℝ q2 p
    have h12 := OMA.R_Erdos101_erdos_101_R1.line_through hL1
      (left_mem_affineSpan_pair ℝ q1 p) hq2_in hq1_ne_q2
    exact hp_off (h12 ▸ right_mem_affineSpan_pair ℝ q1 p)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3.H2 := by
  intro hsparse hsat η hη
  by_cases hcap : η < 1 / 3
  · obtain ⟨d₁, c₁, hc₁, N₁, h1⟩ := hsparse η hη hcap
    obtain ⟨d₂, c₂, hc₂, N₂, h2⟩ := hsat η hη hcap
    refine ⟨max d₁ d₂, min c₁ c₂, lt_min hc₁ hc₂, max N₁ N₂, ?_⟩
    intro S W hN hWS hnc hW q1 q2 q3 hq1 hq2 hq3 hqnc hweb hdeg
      P1 P2 P3 hd12 hd23 hd31 hP1 hP2 hP3 hf1 hf2 hf3
    by_cases hocc : W.card ≤ 2 * P1.card
    · obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
        h1 S W (le_trans (le_max_left _ _) hN) hWS hnc hW q1 q2 q3 hq1 hq2 hq3 hqnc hweb hdeg
          hd12 hd23 hd31 hP1 hP2 hP3 hf1 hf2 hf3 hocc
      refine ⟨F, hFne, hFdeg.trans (le_max_left _ _), ?_⟩
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) hFcap
    · obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
        h2 S W (le_trans (le_max_right _ _) hN) hWS hnc hW q1 q2 q3 hq1 hq2 hq3 hqnc hweb hdeg
          hd12 hd23 hd31 hP1 hP2 hP3 hf1 hf2 hf3 (lt_of_not_ge hocc)
      refine ⟨F, hFne, hFdeg.trans (le_max_right _ _), ?_⟩
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)) hFcap
  · refine ⟨1, 1, zero_lt_one, 1, ?_⟩
    intro S W hN _ _ _ q1 _ _ hq1 _ _ _ hweb _ P1 P2 P3 _ _ _ hP1 _ _ _ _ _
    exfalso
    have h3 : 3 * P1.card ≤ S.card - 1 :=
      three_mul_pencil_le hq1 (fun p hp => (hweb p hp).2.2.2.1)
    have h3r : (3 : ℝ) * (P1.card : ℝ) ≤ (S.card : ℝ) - 1 := by
      have hnat : 3 * P1.card + 1 ≤ S.card := by omega
      have hcast : (3 : ℝ) * (P1.card : ℝ) + 1 ≤ (S.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hge : (1 : ℝ) / 3 ≤ η := le_of_not_gt hcap
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hN
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2
