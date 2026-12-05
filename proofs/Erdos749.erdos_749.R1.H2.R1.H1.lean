import OMAReductions.R_Erdos749_erdos_749_R1_H2_R1

/-!
Bridge for Erdős 749 (`R1.H2.R1.H1`): the cleared-denominator natural-number bound
`(k - 1) * N ≤ k * |(A + A) ∩ [0, N)|` for every `k ≥ 2` implies the real bound
`(1 - 1 / k) * N ≤ |(A + A) ∩ [0, N)|` for every `k ≥ 1`. For `k = 1` the left side is zero,
so any witness (we reuse the one for `k = 2`) works; for `k ≥ 2` we cast to `ℝ` and divide by `k`.
-/

namespace OMABridgeErdos749H2R1H1

theorem real_of_nat_bound (k N c : ℕ) (hk : 1 ≤ k) (h : (k - 1) * N ≤ k * c) :
    (1 - 1 / (k : ℝ)) * (N : ℝ) ≤ (c : ℝ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]; simp
  have h' : ((k : ℝ) - 1) * (N : ℝ) ≤ (k : ℝ) * (c : ℝ) := by
    rw [← hcast]; exact_mod_cast h
  have heq : (1 - 1 / (k : ℝ)) * (N : ℝ) = (((k : ℝ) - 1) * (N : ℝ)) / k := by
    field_simp
  rw [heq, div_le_iff₀ hkpos]
  linarith

end OMABridgeErdos749H2R1H1

theorem OMA.solution : OMA.R_Erdos749_erdos_749_R1_H2_R1.H1 := by
  intro h k hk
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    obtain ⟨A, C, N0, hC, -⟩ := h 2 le_rfl
    refine ⟨A, C, N0, hC, fun N _ => ?_⟩
    subst hk1
    simp
  · obtain ⟨A, C, N0, hC, hN⟩ := h k hk2
    exact ⟨A, C, N0, hC, fun N hN0 =>
      OMABridgeErdos749H2R1H1.real_of_nat_bound k N _ hk (hN N hN0)⟩
