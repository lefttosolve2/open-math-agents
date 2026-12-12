import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R4.H2.R2.H2.R1.H4: hypothesis H4 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R4.H2.R2.H2.R1
-- Credit: @para1lel

-- Allocate one third of the bound to each summand. The square-root term
-- satisfies the required estimate once B² M ≤ T, by squaring both sides.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1.H4 := by
  intro k D hD
  let B := 3 * (2 * D) * (k + 1)
  have hB : 6 * (k + 1) ≤ B := Nat.mul_le_mul_right _ (by omega : 6 ≤ 3 * (2 * D))
  refine ⟨B, by omega, by omega, fun M => ⟨B + B ^ 2 * M, ?_⟩⟩
  intro T hT
  have hs : B * Nat.sqrt (M * T) ≤ T := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = B ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
      _ ≤ B ^ 2 * (M * T) := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
      _ = B ^ 2 * M * T := (mul_assoc _ _ _).symm
      _ ≤ T * T := Nat.mul_le_mul_right _ (by omega)
      _ = T ^ 2 := (sq T).symm
  have hu : B * (T / B + Nat.sqrt (M * T) + 1) ≤ 3 * T := by
    rw [mul_add, mul_add, mul_one]
    have := Nat.mul_div_le T B
    omega
  dsimp [B] at hu ⊢
  linarith only [hu]

