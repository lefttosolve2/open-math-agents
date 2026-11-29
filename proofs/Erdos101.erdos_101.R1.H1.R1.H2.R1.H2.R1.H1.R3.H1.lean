import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3
-- Credit: @trnorga
-- H1 := ∀ (I : Finset ℕ) (f : ℕ → ℕ) (M : ℕ), (∀ i ∈ I, f i ≤ M) → ∑ i ∈ I, f i ≤ M * I.card

/-- A sum of natural numbers, each bounded by `M`, is at most `M` times the number of terms. -/
lemma OMA.sum_le_mul_card (I : Finset ℕ) (f : ℕ → ℕ) (M : ℕ) (hf : ∀ i ∈ I, f i ≤ M) :
    ∑ i ∈ I, f i ≤ M * I.card := by
  calc ∑ i ∈ I, f i ≤ ∑ _i ∈ I, M := Finset.sum_le_sum hf
    _ = M * I.card := by simp [Finset.sum_const, Nat.mul_comm]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H1 := by
  intro I f M hf
  exact OMA.sum_le_mul_card I f M hf
