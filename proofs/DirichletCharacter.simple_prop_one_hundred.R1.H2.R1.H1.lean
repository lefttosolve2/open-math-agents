import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1

-- Step DirichletCharacter.simple_prop_one_hundred.R1.H2.R1.H1: hypothesis H1 of reduction DirichletCharacter.simple_prop_one_hundred.R1.H2.R1
-- Credit: @ryanchard
-- Bridge: take o T := max 0 (1 - Nd/N) (and 0 when N = 0); the pure-ℕ bounds
-- (k - 1) N ≤ k Nd for large T give 0 ≤ o T ≤ 1/k eventually.

open Filter

namespace OMAAuxDirichlet

/-- Pure-ℕ eventual proportion bounds yield a little-o defect function. -/
lemma key (a b : ℝ → ℕ)
    (h : ∀ k : ℕ, 1 ≤ k → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → (k - 1) * a T ≤ k * b T) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (1 - o T) * (a T : ℝ) ≤ b T := by
  refine ⟨fun T => if (a T : ℝ) = 0 then 0 else max 0 (1 - (b T : ℝ) / a T), ?_, ?_⟩
  · have hone : (1 : ℝ → ℝ) = fun _ => (1 : ℝ) := rfl
    rw [hone, Asymptotics.isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨T₀, hT₀⟩ := h (k + 1) (by omega)
    refine ⟨T₀, fun T hT => ?_⟩
    have hk' := hT₀ T hT
    simp only [Nat.add_sub_cancel] at hk'
    have hkR : (k : ℝ) * a T ≤ ((k : ℝ) + 1) * b T := by exact_mod_cast hk'
    rw [Real.dist_eq, sub_zero]
    split_ifs with h0
    · simpa using hε
    · have hA : (0 : ℝ) < a T := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
      rw [abs_of_nonneg (le_max_left _ _)]
      refine lt_of_le_of_lt ?_ hk
      apply max_le (by positivity)
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : (k : ℝ) / ((k : ℝ) + 1) ≤ (b T : ℝ) / a T := by
        rw [div_le_div_iff₀ hk1 hA]; linarith
      have h2 : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
        field_simp; ring
      linarith
  · intro T _
    simp only
    split_ifs with h0
    · rw [h0]; simp
    · have hA : (0 : ℝ) < a T := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
      rcases le_total (1 - (b T : ℝ) / a T) 0 with hm | hm
      · rw [max_eq_left hm, sub_zero, one_mul]
        have : (1 : ℝ) ≤ b T / a T := by linarith
        rwa [le_div_iff₀ hA, one_mul] at this
      · rw [max_eq_right hm, sub_sub_cancel, div_mul_cancel₀ _ (ne_of_gt hA)]

end OMAAuxDirichlet

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1.H1 := by
  intro h M _ χ hχ
  exact OMAAuxDirichlet.key (fun T => ZetaZeros.N (DirichletCharacter.LFunction χ) T (2 * T))
    (fun T => ZetaZeros.Nd (DirichletCharacter.LFunction χ) T (2 * T)) (h M χ hχ)
