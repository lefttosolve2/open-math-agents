import OMAReductions.R_oeis_a064097_R2

theorem OMA.solution : OMA.R_oeis_a064097_R2.H2 := by
  intro a ha u v hu hv hau hav
  have hu0 : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ha u v hu hv]
  push_cast
  rw [Real.log_mul hu0 hv0]
  linarith
