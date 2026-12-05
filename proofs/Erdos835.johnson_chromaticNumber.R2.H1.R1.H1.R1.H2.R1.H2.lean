import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1

-- Step Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1.H2.R1
-- Credit: @markgoho
-- H2 := ∀ k : ℕ, 3 ≤ k → Odd (k+1) →     ((∃ C : Finset (Fin (2*k)) → Fin (k+1),       (∀ S T, S.card = k → T.card = k → (S ∩ T).card + 1 = k → C S ≠ C T) ∧       (∀ S, S.card = k → C Sᶜ = C S)) ↔     (∃ (c d : Finset (Fin (2*k - 2)) → Fin (k+1)),       (∀ S T, S.card = k-1 → T.card = k-1 → (S ∩ T).card + 1 = k-1 → c S ≠ c T) ∧       (∀ S, S.card = k-1 → c S ≠ c Sᶜ) ∧       (∀ T S : Finset (Fin (2*k - 2)), T.card = k-2 → S.card = k-1 → T ⊆ S →         c S ≠ d T ∧ c Sᶜ ≠ d T)))

theorem OMA.solution : OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1.H2 := by
  exact OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1.bridge_from_parent
