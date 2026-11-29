import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Count common neighbors of triples of noncollinear centers in the rich-line graph. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ,
  ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    η * S.card ≤ W.card →
    (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ T Q : Finset ℝ², T ⊆ W ∧ b * S.card ≤ T.card ∧ Q ⊆ S ∧
      Q.card = 3 ∧ ¬ Collinear ℝ (Q : Set ℝ²) ∧
      (∀ p ∈ T, ∀ q ∈ Q, p ≠ q ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²))

/-- The geometric core restricted to three simultaneous pencils. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    η * S.card ≤ W.card →
    (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ Q : Finset ℝ², Q ⊆ S → Q.card = 3 → ¬ Collinear ℝ (Q : Set ℝ²) →
    (∀ p ∈ W, ∀ q ∈ Q, p ≠ q ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Independent samples all hit a fixed zero set with the product probability. -/
def H3 : Prop :=
  ∀ (d m : ℕ) (c : ℝ), 0 < c → ∀ W : Finset ℝ²,
  ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    c * W.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card →
    c ^ m * (W.card : ℝ) ^ m ≤ ((Finset.univ : Finset (Fin m → W)).filter (fun x =>
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ d ∧
        ∀ i, eval (fun j => (x i).val j) G = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1.H1 := by
  intro centers curve sampling η hη
  obtain ⟨b, hb, N, hN⟩ := centers η hη
  let a := min b η
  obtain ⟨d, c, hc, M, hM⟩ := curve a (lt_min hb hη)
  let m := (d + 1) * (d + 2) / 2
  refine ⟨d, c ^ m, pow_pos hc _, max N M, ?_⟩
  intro S W hsize hWS hcap hd hr
  obtain ⟨T, Q, hTW, ht, hQ, hthree, hnc, hp⟩ :=
    hN S W ((le_max_left ..).trans hsize) hWS hcap hd hr
  have small (x : ℝ) (hx : 0 ≤ x) : a * x ≤ η * x :=
    mul_le_mul_of_nonneg_right (min_le_right ..) hx
  obtain ⟨F, hf, hdeg, hz⟩ := hM S T ((le_max_right ..).trans hsize)
    (hTW.trans hWS) hcap ((mul_le_mul_of_nonneg_right (min_le_left ..)
      (Nat.cast_nonneg S.card)).trans ht) (fun p h => by
        obtain ⟨A, hA, hlines⟩ := hr p (hTW h)
        exact ⟨A, (small _ (Nat.cast_nonneg _)).trans hA, hlines⟩) Q hQ hthree hnc hp
  apply sampling d m c hc W F hf hdeg
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hWS) hc.le).trans
    (hz.trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hTW)))

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1
