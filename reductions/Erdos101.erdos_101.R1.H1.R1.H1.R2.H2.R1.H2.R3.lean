import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * A.card ≤ S.card * (S.card - 1)

def H2 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card

def H3 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
    ∀ L ∈ A, ∃ m b : ℝ, ∀ p ∈ S, p ∈ L → p 1 = m * p 0 + b

def H4 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ n : ℕ, N ≤ n → ∀ T V B : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T →
  NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
  ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4) (G' : Finset (AffineSubspace ℝ ℝ²)),
  n ^ 2 ≤ s * G'.card →
  (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
    ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
      a ≠ b ∧ c' ≠ e ∧ line[ℝ, a, b] ≠ line[ℝ, c', e] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c', e]) →
  (∀ L ∈ G', 3 ≤ (V.filter (fun p => p ∈ L)).card) →
  (∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ p ∈ T, p ∈ L → p ∉ B) ∧
    (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q → ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ, a, b]) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
    ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧ ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i, j)) →
  12 * G'.card ≤ T.card * (T.card - 1) →
  (∀ p ∈ T, 3 * (G'.filter (fun L => p ∈ L)).card + 1 ≤ T.card) →
  (∀ L ∈ G', ∃ m b : ℝ, ∀ p ∈ T, p ∈ L → p 1 = m * p 0 + b) →
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
    c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 s C hs
  obtain ⟨d, c, hc, N, hN⟩ := h4 s C hs
  refine ⟨d, c, hc, N, fun n hn T V B hTn hBV hVT h5 hB W χ G' hGcard hW hG3 hG => ?_⟩
  have hG4 : ∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun L hL => (hG L hL).1
  have hGnv : ∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      ∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 := fun L hL => ⟨(hG L hL).1, (hG L hL).2.2.2.1⟩
  exact hN n hn T V B hTn hBV hVT h5 hB W χ G' hGcard hW hG3 hG (h1 T h5 G' hG4) (h2 T h5 G' hG4) (h3 T G' hGnv)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R3
