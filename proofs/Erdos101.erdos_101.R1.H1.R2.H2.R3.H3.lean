import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R3
-- Credit: @heftystepon123-bit

open scoped Classical BigOperators in
open EuclideanGeometry Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3.H3 := by
  intro η hη S W1 W2 hW1 hW2 B hB h1
  have key : ∀ W : Finset ℝ², W ⊆ S → (∀ L ∈ B, (W.filter (· ∈ L)).card = 1) →
      η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W, ((B.filter (p ∈ ·)).card : ℝ) ^ 2 := by
    intro W hWS hW1'
    have hsum_nat : ∑ p ∈ W, (B.filter (p ∈ ·)).card = B.card := by
      calc ∑ p ∈ W, (B.filter (p ∈ ·)).card
          = ∑ L ∈ B, (W.filter (· ∈ L)).card := by simp only [card_filter]; exact sum_comm
        _ = ∑ _ ∈ B, 1 := sum_congr rfl hW1'
        _ = B.card := by simp
    have hsum : ∑ p ∈ W, ((B.filter (p ∈ ·)).card : ℝ) = (B.card : ℝ) := by exact_mod_cast hsum_nat
    have hcs : (B.card : ℝ) ^ 2 ≤ (W.card : ℝ) * ∑ p ∈ W, ((B.filter (p ∈ ·)).card : ℝ) ^ 2 := by
      rw [← hsum]
      exact sq_sum_le_card_mul_sum_sq
    have hWle : (W.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast card_le_card hWS
    have hsq_nn : 0 ≤ ∑ p ∈ W, ((B.filter (p ∈ ·)).card : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    by_cases hS0 : S.card = 0
    · simp [hS0, hsq_nn]
    · have hSpos : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hS0
      have hBsq : (η * (S.card : ℝ) ^ 2) ^ 2 ≤ (B.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hB 2
      have h1' : (η * (S.card : ℝ) ^ 2) ^ 2 ≤ (S.card : ℝ) * ∑ p ∈ W, ((B.filter (p ∈ ·)).card : ℝ) ^ 2 :=
        hBsq.trans (hcs.trans (mul_le_mul_of_nonneg_right hWle hsq_nn))
      nlinarith
  exact ⟨key W1 hW1 fun L hL => (h1 L hL).1, key W2 hW2 fun L hL => (h1 L hL).2⟩
