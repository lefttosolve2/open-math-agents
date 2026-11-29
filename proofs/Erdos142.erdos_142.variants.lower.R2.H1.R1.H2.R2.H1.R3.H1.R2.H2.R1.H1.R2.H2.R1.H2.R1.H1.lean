import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R1.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R1.H1.R2.H2.R1.H2.R1
-- Credit: @drdedge
-- H1 := ∀ (n : ℕ) (T : Finset ℕ), T ⊆ Icc 1 n →     let t := (T.card : ℝ)     let p := 2*(n : ℝ)+1     let μ := t^2/p     let C := fun d : ℕ => ((T.filter fun x => x+d∈T).card : ℝ)     2 * (∑ d ∈ Icc 1 n, (C d - μ)^2) + (t-μ)^2 =       t^2 + 2 * (∑ d ∈ Icc 1 n, (C d)^2) - t^4/p

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  exact OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1.positive_variance
