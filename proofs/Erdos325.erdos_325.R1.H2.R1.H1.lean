import OMAReductions.R_Erdos325_erdos_325_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R1_H2_R1.H1 := by
  rintro f ⟨m, A, hm, h⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let δ : ℝ := (m : ℝ)⁻¹
  have hδ : 0 < δ := inv_pos.2 hmR
  have hmδ : (m : ℝ) * δ = 1 := mul_inv_cancel₀ hmR.ne'
  have hs : 1 ≤ 3 * m := by omega
  have he : ((3 * m - 1 : ℕ) : ℝ) * δ = 3 - δ := by
    rw [Nat.cast_sub hs]
    push_cast
    calc
      (3 * (m : ℝ) - 1) * δ = 3 * ((m : ℝ) * δ) - δ := by ring
      _ = 3 - δ := by rw [hmδ]; ring
  refine ⟨δ, hδ, (A : ℝ) ^ δ, fun B => ?_⟩
  have hcast : (f B : ℝ) ^ m ≤ (A : ℝ) * (B : ℝ) ^ (3 * m - 1 : ℕ) := by
    exact_mod_cast h B
  have hroot := Real.rpow_le_rpow (by positivity) hcast hδ.le
  rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity), hmδ, Real.rpow_one,
      ← Real.rpow_natCast_mul (by positivity), he] at hroot
  exact hroot
