import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H1 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (1 / ε))
  have hkR : (0 : ℝ) < k := (le_max_left _ _).trans_lt hk
  have hkN : 0 < k := by exact_mod_cast hkR
  have hkε : (1 : ℝ) < (k : ℝ) * ε :=
    (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hk)
  refine ⟨k, hkN, fun x B hx => ?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | hp
  · simp
  have hbase : (1 : ℝ) ≤ x := by exact_mod_cast hp
  have hnonneg : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hexp : ((k + 1 : ℕ) : ℝ) ≤ (1 + ε) * (k : ℝ) := by
    push_cast
    linarith [mul_comm ε (k : ℝ)]
  have hin : (x : ℝ) ^ (k + 1) ≤ (B : ℝ) ^ k := by
    calc
      (x : ℝ) ^ (k + 1) = (x : ℝ) ^ ((k + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (x : ℝ) ^ ((1 + ε) * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hbase hexp
      _ = ((x : ℝ) ^ (1 + ε)) ^ k := Real.rpow_mul_natCast hnonneg _ _
      _ ≤ (B : ℝ) ^ k := pow_le_pow_left₀ (Real.rpow_nonneg hnonneg _) hx _
  exact_mod_cast hin
