import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R2
-- Credit: @synrize
-- H2 := ∀ (I : Finset ℕ) (f : ℕ → ℕ) (k : ℕ), (∀ i ∈ I, k ≤ f i) → k * I.card ≤ ∑ i ∈ I, f i
--
-- This is `Finset.card_nsmul_le_sum` (each term is at least `k`, so the sum is at least
-- `k` added `I.card` times), with the multiplication written in the other order.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2.H2 := by
  intro I f k h
  have h' : I.card * k ≤ ∑ i ∈ I, f i := Finset.card_nsmul_le_sum I f k h
  simpa [Nat.mul_comm] using h'
