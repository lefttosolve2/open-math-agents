import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2_H1_R1

-- Step Erdos40.erdos_40.variants.weaker.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos40.erdos_40.variants.weaker.R1.H1.R2.H1.R1
-- Credit: @Whiteoak789
-- H1 := ∀ d L m : ℕ, 0<d → ∃ U : ℕ, ∀ B : Finset ℕ, B ⊆ range (U+1) →     (∀ s : ℕ, ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)).card ≤ 4) →     (∀ n ∈ Finset.Icc L U, n ≤ (d^2*((B : Set ℕ) ∩ Set.Icc 1 n).ncard)^2) →     ∃ h ∈ Finset.Icc 1 U, ∃ C ∈ (range (U+1)).powerset, m ≤ C.card ∧ IsSidon (C : Set ℕ) ∧       (∀ x ∈ C, x+h ∉ C) ∧ ∀ x ∈ C, x ∈ B ∧ x+h ∈ B

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2_H1_R1.H1 := by
  exact OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2_H1_R1.marked_window

