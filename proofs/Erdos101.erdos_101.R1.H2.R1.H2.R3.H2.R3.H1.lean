import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H1 := by
  intro η hη n U V W hW Q hQ
  by_contra hcon
  push Not at hcon
  have hsub : Q ⊆ W.biUnion (fun z₀ => Q.filter (fun q =>
      z₀ ≠ q.1.1 ∧ z₀ ≠ q.2.1 ∧ z₀ ≠ q.1.2 ∧ z₀ ≠ q.2.2 ∧
      z₀ ∈ line[ℝ, q.1.1, q.2.1] ∧ z₀ ∈ line[ℝ, q.1.2, q.2.2])) := by
    intro q hq
    obtain ⟨_, _, _, z, hz, h⟩ := (Finset.mem_filter.mp hq).2
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨hq, h⟩⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h1 : (Q.card : ℝ) ≤ ∑ z₀ ∈ W, ((Q.filter (fun q =>
      z₀ ≠ q.1.1 ∧ z₀ ≠ q.2.1 ∧ z₀ ≠ q.1.2 ∧ z₀ ≠ q.2.2 ∧
      z₀ ∈ line[ℝ, q.1.1, q.2.1] ∧ z₀ ∈ line[ℝ, q.1.2, q.2.2])).card : ℝ) := by
    exact_mod_cast hcard
  have h2 := h1.trans (Finset.sum_le_card_nsmul W _ (η * (n : ℝ) ^ 2) hcon)
  rw [nsmul_eq_mul] at h2
  have hWn : (W.card : ℝ) ≤ n := by exact_mod_cast hW
  have h3 : (W.card : ℝ) * (η * (n : ℝ) ^ 2) ≤ (n : ℝ) * (η * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hWn (by positivity)
  have e : (n : ℝ) * (η * (n : ℝ) ^ 2) = η * (n : ℝ) ^ 3 := by ring
  linarith
