import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ (T U' : Finset ℝ²) (A' : Finset (AffineSubspace ℝ ℝ²)),
    NonCollinearFor 5 (T : Set ℝ²) → U' ⊆ T →
    (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U' : Set ℝ²)) →
    let V := fun p : ℝ² => U'.filter (fun q => p ≠ q ∧ ∃ L ∈ A', p ∈ L ∧ q ∈ L)
    (∑ p ∈ U', ∑ q ∈ U', ((V p ∩ V q).card) ^ 2) ≤ 12 * A'.card * T.card ^ 2

-- Count lines with a shared base endpoint.
def H2 : Prop :=
  ∀ C D m : ℕ, ∃ N : ℕ, ∀ T B : Finset ℝ²,
    let K := (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ p ∈ T \ B, (K.filter (fun L => p ∈ L)).card ≤ D) →
    ∀ U' : Finset ℝ², U' ⊆ T \ B →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U' : Set ℝ²) ∧
          (∀ p ∈ U', ∀ q ∈ U', p ≠ q → p ∈ L → q ∈ L →
            (∀ M ∈ K, p ∈ M → q ∉ M) ∧
            (∀ r ∈ T \ B, ∀ M1 ∈ K, ∀ M2 ∈ K, p ∈ M1 → r ∈ M1 → r ∈ M2 → q ∉ M2))) →
        let shared := fun L : AffineSubspace ℝ ℝ² => ∃ p ∈ U', ∃ q ∈ U', p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
          ∃ a ∈ B, ∃ M ∈ K, ∃ M' ∈ K, a ∈ M ∧ p ∈ M ∧ a ∈ M' ∧ q ∈ M'
        m * (A'.filter shared).card < T.card ^ 2

-- Count lines whose distinct points have disjoint sets of base endpoints.
def H3 : Prop :=
  ∀ C D m : ℕ, ∃ N : ℕ, ∀ T B : Finset ℝ²,
    let K := (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ p ∈ T \ B, (K.filter (fun L => p ∈ L)).card ≤ D) →
    ∀ U' : Finset ℝ², U' ⊆ T \ B →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U' : Set ℝ²) ∧
          (∀ p ∈ U', ∀ q ∈ U', p ≠ q → p ∈ L → q ∈ L →
            (∀ M ∈ K, p ∈ M → q ∉ M) ∧
            (∀ r ∈ T \ B, ∀ M1 ∈ K, ∀ M2 ∈ K, p ∈ M1 → r ∈ M1 → r ∈ M2 → q ∉ M2))) →
        let shared := fun L : AffineSubspace ℝ ℝ² => ∃ p ∈ U', ∃ q ∈ U', p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
          ∃ a ∈ B, ∃ M ∈ K, ∃ M' ∈ K, a ∈ M ∧ p ∈ M ∧ a ∈ M' ∧ q ∈ M'
        m * (A'.filter (fun L => ¬ shared L)).card < T.card ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro walks shared separate C D m
  obtain ⟨N, hN⟩ := shared C D (24 * m)
  obtain ⟨P, hP⟩ := separate C D (24 * m)
  refine ⟨max N P, ?_⟩
  intro T B
  dsimp only
  intro hn hnc hBT hsize hgen hD U hU A hA
  have x := hN T B ((le_max_left _ _).trans hn) hnc hBT hsize hgen hD U hU A hA
  have y := hP T B ((le_max_right _ _).trans hn) hnc hBT hsize hgen hD U hU A hA
  dsimp only at x y
  have z := walks T U A hnc (hU.trans Finset.sdiff_subset) (fun L h => (hA L h).1)
  have total := Nat.add_lt_add x y
  rw [← Nat.mul_add, Finset.card_filter_add_card_filter_not] at total
  have small : m * (12 * A.card) < T.card ^ 2 := by nlinarith only [total]
  have positive : 0 < T.card ^ 2 := Nat.zero_lt_of_lt small
  calc
    _ ≤ m * (12 * A.card * T.card ^ 2) := Nat.mul_le_mul_left _ z
    _ = (m * (12 * A.card)) * T.card ^ 2 := by ring
    _ < T.card ^ 2 * T.card ^ 2 := Nat.mul_lt_mul_of_pos_right small positive
    _ = _ := by ring

end OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R1_H2_R1_H2_R1
