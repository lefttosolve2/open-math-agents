import OMAReductions.R_Bugeaud08_problem_10_8_R1
theorem OMA.solution : OMA.R_Bugeaud08_problem_10_8_R1.H1 := by
  intro ξ p hp h
  have : Fact p.Prime := ⟨hp⟩
  have hle : ∀ n : ℕ, ((padicNorm p n : ℚ) : ℝ) ≤ 1 := by
    intro n
    exact_mod_cast padicNorm.of_nat (p := p) n
  have hnn : ∀ n : ℕ, (0 : ℝ) ≤ ((padicNorm p n : ℚ) : ℝ) := by
    intro n
    exact_mod_cast padicNorm.nonneg (p := p) (n : ℚ)
  have hpos : ∀ x ∈ {x : ℝ | ∃ q : ℕ, 1 ≤ q ∧
      x = q * padicNorm p q * distToNearestInt (q * ξ)}, 0 ≤ x := by
    rintro x ⟨q, _, rfl⟩
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg q) (hnn q)) (distToNearestInt_nonneg _)
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    obtain ⟨q, hq1, hq⟩ := h ε hε
    refine (csInf_le (⟨0, hpos⟩) ⟨q, hq1, rfl⟩).trans (le_trans ?_ hq.le)
    calc (q : ℝ) * ((padicNorm p q : ℚ) : ℝ) * distToNearestInt (q * ξ)
        ≤ (q : ℝ) * 1 * distToNearestInt (q * ξ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle q) (Nat.cast_nonneg q)) (distToNearestInt_nonneg _)
      _ = q * distToNearestInt (q * ξ) := by ring
  · exact le_csInf (⟨_, 1, le_refl 1, rfl⟩) hpos
