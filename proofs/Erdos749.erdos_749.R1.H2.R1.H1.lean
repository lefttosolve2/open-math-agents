import OMAReductions.R_Erdos749_erdos_749_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos749_erdos_749_R1_H2_R1.H1 := by
  intro h k hk
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · obtain ⟨A, C, N0, hs, -⟩ := h 2 le_rfl
    exact ⟨A, C, N0, hs, fun N _ => by simp⟩
  · obtain ⟨A, C, N0, hs, hN⟩ := h k hk2
    refine ⟨A, C, N0, hs, fun N hN0 => ?_⟩
    have h1 := hN N hN0
    have h2 := (Nat.cast_le (α := ℝ)).mpr h1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h2
    have hk0 : (0:ℝ) < k := by positivity
    have e : (k:ℝ) * (1 / k) = 1 := mul_one_div_cancel hk0.ne'
    refine le_of_mul_le_mul_left ?_ hk0
    have e2 : (k:ℝ) * ((1 - 1 / k) * N) = (k - 1) * N := by
      calc (k:ℝ) * ((1 - 1 / k) * N) = k * N - (k * (1 / k)) * N := by ring
        _ = (k - 1) * N := by rw [e]; ring
    rw [e2]
    exact h2
