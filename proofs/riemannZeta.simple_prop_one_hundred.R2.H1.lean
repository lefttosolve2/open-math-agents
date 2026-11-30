import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R2

namespace A5Bridge

theorem key (c : ℝ) (A B : ℝ → ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀, (j:ℝ) * (c * (A T : ℝ) - (B T : ℝ)) ≤ (A T : ℝ)) :
    ∃ o : ℝ → ℝ, o =o[Filter.atTop] (1 : ℝ → ℝ) ∧ ∀ T, (c - o T) * (A T : ℝ) ≤ (B T : ℝ) := by
  refine ⟨fun T => max 0 ((c * (A T : ℝ) - (B T : ℝ)) / (A T : ℝ)), ?_, ?_⟩
  · rw [show (1 : ℝ → ℝ) = fun _ => (1:ℝ) from rfl, Asymptotics.isLittleO_one_iff]
    rw [tendsto_order]
    constructor
    · intro a ha
      exact Filter.Eventually.of_forall fun T => lt_of_lt_of_le ha (le_max_left _ _)
    · intro b hb
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hb
      obtain ⟨T₀, hT₀⟩ := h (n+1) (by omega)
      rw [Filter.eventually_atTop]
      refine ⟨T₀, fun T hT => lt_of_le_of_lt ?_ hn⟩
      have hj := hT₀ T hT
      push_cast at hj
      apply max_le (by positivity)
      rcases (Nat.cast_nonneg (A T) : (0:ℝ) ≤ A T).eq_or_lt with h0 | h0
      · rw [← h0, div_zero]; positivity
      · rw [div_le_div_iff₀ h0 (by positivity)]
        linarith
  · intro T
    rcases (Nat.cast_nonneg (A T) : (0:ℝ) ≤ A T).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have e : (c - (c * (A T : ℝ) - (B T : ℝ)) / (A T : ℝ)) * (A T : ℝ) = (B T : ℝ) := by
        field_simp; ring
      calc (c - max 0 ((c * (A T : ℝ) - (B T : ℝ)) / (A T : ℝ))) * (A T : ℝ)
          ≤ (c - (c * (A T : ℝ) - (B T : ℝ)) / (A T : ℝ)) * (A T : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ h0.le
            exact sub_le_sub_left (le_max_right _ _) c
        _ = (B T : ℝ) := e

end A5Bridge

open ZetaZeros in
theorem OMA.solution : OMA.R_riemannZeta_simple_prop_one_hundred_R2.H1 := by
  intro h
  obtain ⟨o, ho, hle⟩ := A5Bridge.key 1 (fun T => N riemannZeta T (2 * T))
    (fun T => Ns riemannZeta T (2 * T)) (by
      intro j hj
      obtain ⟨T₀, hT₀⟩ := h j hj
      refine ⟨T₀, fun T hT => ?_⟩
      have h3 : (((j - 1) * N riemannZeta T (2 * T) : ℕ) : ℝ) ≤
          ((j * Ns riemannZeta T (2 * T) : ℕ) : ℝ) := by exact_mod_cast hT₀ T hT
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj, Nat.cast_one] at h3
      linarith)
  exact ⟨o, ho, fun T _ => hle T⟩
