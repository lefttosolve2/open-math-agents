import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Choose an interpolant for each sample with one point omitted. A singular
square sample has a redundant evaluation row, so at least one of these
interpolants also vanishes at the omitted point. -/
def H1 : Prop :=
  ∀ (d : ℕ) (W : Finset ℝ²),
    let m := (d + 1) * (d + 2) / 2
    ∃ P : (i : Fin m) → ({j : Fin m // j ≠ i} → W) → MvPolynomial (Fin 2) ℝ,
      (∀ i y, P i y ≠ 0 ∧ (P i y).totalDegree ≤ d) ∧
      ∀ x : Fin m → W, (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ i, eval (fun j => (x i).val j) F = 0) →
        ∃ i, eval (fun j => (x i).val j) (P i (fun j => x j.val)) = 0

/-- A family of coordinate tests covering a positive fraction of a Cartesian
power has a large fiber after fixing all but one coordinate. -/
def H2 : Prop :=
  ∀ (m : ℕ) (W : Finset ℝ²), W.Nonempty → ∀ (δ : ℝ), 0 < δ →
    ∀ (A : (i : Fin m) → ({j : Fin m // j ≠ i} → W) → Finset ℝ²)
      (G : Finset (Fin m → W)),
    (∀ x ∈ G, ∃ i, (x i).val ∈ A i (fun j => x j.val)) →
    δ * (W.card : ℝ) ^ m ≤ G.card →
    ∃ i y, δ / ((m : ℝ) + 1) * W.card ≤ (A i y).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1.H2 := by
  classical
  intro hinterp hcover d δ hδ
  let m := (d + 1) * (d + 2) / 2
  refine ⟨δ / ((m : ℝ) + 1), by positivity, ?_⟩
  intro W
  dsimp only
  intro hgood
  by_cases hW : W.Nonempty
  · obtain ⟨P, hP, hhit⟩ := hinterp d W
    let A (i : Fin m) (y : {j : Fin m // j ≠ i} → W) :=
      W.filter (fun p => eval (fun j => p j) (P i y) = 0)
    obtain ⟨i, y, hy⟩ := hcover m W hW δ hδ A _ (by
      intro x hx
      obtain ⟨i, hi⟩ := hhit x (Finset.mem_filter.mp hx).2
      exact ⟨i, Finset.mem_filter.mpr ⟨(x i).property, hi⟩⟩) hgood
    exact ⟨P i y, (hP i y).1, (hP i y).2, hy⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hW]
    exact ⟨1, one_ne_zero, by simp, by simp⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H2_R1
