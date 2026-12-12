import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Incidence geometry forces a positive proportion of square interpolation
samples to admit a nonzero vanishing polynomial. Sampling is with replacement. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
  ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    η * S.card ≤ W.card →
    (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    let m := (d + 1) * (d + 2) / 2
    let good := (Finset.univ : Finset (Fin m → W)).filter (fun x =>
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ i, eval (fun j => (x i).val j) F = 0)
    δ * (W.card : ℝ) ^ m ≤ good.card

/-- The first evaluation that fails to increase rank lies on the zero set
of a nonzero polynomial in the kernel of the preceding evaluations.
Summing over its possible positions gives the concentration estimate. -/
def H2 : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ b : ℝ, 0 < b ∧ ∀ W : Finset ℝ²,
    let m := (d + 1) * (d + 2) / 2
    let good := (Finset.univ : Finset (Fin m → W)).filter (fun x =>
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ i, eval (fun j => (x i).val j) F = 0)
    δ * (W.card : ℝ) ^ m ≤ good.card →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      b * W.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1.H2 := by
  intro hgeom hsample η hη
  obtain ⟨d, δ, hδ, N, hg⟩ := hgeom η hη
  obtain ⟨b, hb, hs⟩ := hsample d δ hδ
  refine ⟨d, b * η, mul_pos hb hη, N, ?_⟩
  intro S W hN hsub hcap _ hdensity q1 q2 q3 _ _ _ _ _ hrich
  dsimp only
  intro _ _ _ _ _ _ _ _ _ _ _ _ A0 _ _ t _
  obtain ⟨F, hF, hdeg, hcount⟩ := hs W (hg S W hN hsub hcap hdensity hrich)
  refine ⟨F, hF, hdeg, ?_⟩
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hdensity hb.le) hcount

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R3
