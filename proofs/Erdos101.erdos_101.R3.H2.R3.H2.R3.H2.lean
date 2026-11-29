import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R3
-- Credit: @heftystepon123-bit

open scoped Classical BigOperators in
open EuclideanGeometry Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3.H2 := by
  intro U Δ hΔ
  have hsum : ∑ v ∈ U, (Δ.filter (v ∈ ·)).card = 3 * Δ.card := by
    calc ∑ v ∈ U, (Δ.filter (v ∈ ·)).card
        = ∑ s ∈ Δ, (U.filter (· ∈ s)).card := by simp only [card_filter]; exact sum_comm
      _ = ∑ _ ∈ Δ, 3 := sum_congr rfl fun s hs => by
          obtain ⟨hsU, hs3⟩ := mem_powersetCard.mp (hΔ hs)
          rw [show U.filter (· ∈ s) = s from by ext x; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨hsU h, h⟩⟩, hs3]
      _ = 3 * Δ.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hcs : (∑ v ∈ U, ((Δ.filter (v ∈ ·)).card : ℤ)) ^ 2 ≤
      (U.card : ℤ) * ∑ v ∈ U, ((Δ.filter (v ∈ ·)).card : ℤ) ^ 2 := sq_sum_le_card_mul_sum_sq
  have hsumZ : ∑ v ∈ U, ((Δ.filter (v ∈ ·)).card : ℤ) = 3 * (Δ.card : ℤ) := by exact_mod_cast hsum
  rw [hsumZ, mul_pow] at hcs
  exact_mod_cast hcs
