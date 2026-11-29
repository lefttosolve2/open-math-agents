import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Incidence bound for singular samples in the rectangular monomial basis. -/
def H1 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ,
  ∀ U V : Finset ℝ², K ≤ U.card → V ⊆ U → a * U.card ≤ V.card →
    NonCollinearFor 5 (U : Set ℝ²) →
    (∀ p ∈ V, 3 ≤ (U.filter (fun z => z 0 = p 0)).card ∧
      3 ≤ (U.filter (fun z => z 1 = p 1)).card ∧
      p ≠ 0 ∧ 4 ≤ (U.filter (fun z => z 0 * p 1 = z 1 * p 0)).card) →
    (∀ p ∈ V, ∃ A : Finset (AffineSubspace ℝ ℝ²), a * U.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    let I := Fin n × Fin n
    let bad := (Finset.univ : Finset (I → ↥V)).filter (fun t =>
      (Matrix.of (fun i j : I =>
        ((t i).val 0) ^ j.1.val * ((t i).val 1) ^ j.2.val)).det = 0)
    c * (V.card : ℝ) ^ (n * n) ≤ bad.card

/-- Expose the rows of a random evaluation matrix in order. At the first
failure to increase rank, the sampled point lies on a zero set determined
by preceding rows. Summing over the possible first failures costs n squared. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ c : ℝ, 0 < c → ∀ V : Finset ℝ²,
    let I := Fin n × Fin n
    let bad := (Finset.univ : Finset (I → ↥V)).filter (fun t =>
      (Matrix.of (fun i j : I =>
        ((t i).val 0) ^ j.1.val * ((t i).val 1) ^ j.2.val)).det = 0)
    c * (V.card : ℝ) ^ (n * n) ≤ bad.card →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2 * n ∧
      (c / (n * n : ℕ)) * V.card ≤ (V.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro incidence extract a ha
  obtain ⟨n, hn, c, hc, K, hK⟩ := incidence a ha
  refine ⟨2 * n, c / (n * n : ℕ) * a, by positivity, K, ?_⟩
  intro U V hsize hsub hmass hcap hfib hlines
  obtain ⟨F, hF, hdeg, hcount⟩ := extract n hn c hc V
    (hK U V hsize hsub hmass hcap hfib hlines)
  refine ⟨F, hF, hdeg, ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hmass (by positivity)).trans hcount

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
