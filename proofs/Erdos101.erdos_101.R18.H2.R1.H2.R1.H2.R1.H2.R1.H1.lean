import OMAReductions.R_Erdos101_erdos_101_R18_H2_R1_H2_R1_H2_R1_H2_R1

-- Proof of Erdos101.erdos_101.R18.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @TheBarLab

/-!
# Quantitative Markov Rich-Pair Averaging Proof (`R23.H2.R1.H2.R1.H1`)

Direct proof of `OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1_H2_R1_H2_R1.H1`: partitioning `I` into heavy
elements (`w i ≥ (c / 2) * M`, capped at `M`) and light elements (`w i < (c / 2) * M`, capped at
`(c / 2) * M` with `|I| ≤ M²`) forces at least `(c / 2) * M²` heavy elements.
-/

open scoped Classical BigOperators Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro c M I w hc hM hIcard hwle hsum
  let R := I.filter (fun i => (c / 2) * (M : ℝ) ≤ (w i : ℝ))
  let L := I.filter (fun i => ¬ ((c / 2) * (M : ℝ) ≤ (w i : ℝ)))
  have hdisj : Disjoint R L := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : R ∪ L = I := by
    ext i; simp only [R, L, Finset.mem_union, Finset.mem_filter]
    by_cases h : (c / 2) * (M : ℝ) ≤ (w i : ℝ) <;> tauto
  have hsplit : ∑ i ∈ I, (w i : ℝ) = ∑ i ∈ R, (w i : ℝ) + ∑ i ∈ L, (w i : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hR_le : ∑ i ∈ R, (w i : ℝ) ≤ (R.card : ℝ) * (M : ℝ) := by
    calc ∑ i ∈ R, (w i : ℝ)
        ≤ ∑ _i ∈ R, (M : ℝ) := Finset.sum_le_sum fun i hi =>
          Nat.cast_le.mpr (hwle i (Finset.mem_filter.mp hi).1)
      _ = (R.card : ℝ) * (M : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hL_le : ∑ i ∈ L, (w i : ℝ) ≤ (M : ℝ) ^ 2 * ((c / 2) * (M : ℝ)) := by
    have h1 : ∑ i ∈ L, (w i : ℝ) ≤ (L.card : ℝ) * ((c / 2) * (M : ℝ)) := by
      calc ∑ i ∈ L, (w i : ℝ)
          ≤ ∑ _i ∈ L, ((c / 2) * (M : ℝ)) := Finset.sum_le_sum fun i hi =>
            le_of_not_ge (Finset.mem_filter.mp hi).2
        _ = (L.card : ℝ) * ((c / 2) * (M : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hLI : (L.card : ℝ) ≤ (I.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have h2 : (L.card : ℝ) * ((c / 2) * (M : ℝ)) ≤ (M : ℝ) ^ 2 * ((c / 2) * (M : ℝ)) :=
      mul_le_mul_of_nonneg_right (hLI.trans hIcard) (by positivity)
    exact h1.trans h2
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmul : (c / 2) * (M : ℝ) ^ 2 * (M : ℝ) ≤ (R.card : ℝ) * (M : ℝ) := by nlinarith
  exact le_of_mul_le_mul_right hmul hMr
