import OMAStatements.S_arxiv_2611_02025

-- Problem: An entropic barrier to equilibration in the DNLS equation (two elementary extremal values)
-- Upstream: formal-conjectures statements/arxiv-2611.02025.lean:0 (declaration OMA.S_arxiv_2611_02025.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- With b = a / sqrt 2: a^2 = 2 b^2 and sqrt 2 * a = 2 b. For z < b the numerator is (b - z)(b + z)
-- and the denominator max z (a/2) is at most b + z, so F a b z >= 2 b, with equality at z = b.
-- For the second claim, (z + t)^2 <= 2 (z^2 + t^2) = 2 a^2 with t = sqrt (a^2 - z^2).

open OMA.S_arxiv_2611_02025 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02025.main := by
  intro ε hε a
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsle : Real.sqrt 2 ≤ 2 := by nlinarith
  have hsge : 1 ≤ Real.sqrt 2 := by nlinarith
  have hb : a / Real.sqrt 2 * Real.sqrt 2 = a := div_mul_cancel₀ a hs0.ne'
  have hb0 : 0 < a / Real.sqrt 2 := div_pos ha hs0
  generalize a / Real.sqrt 2 = b at hb hb0 ⊢
  generalize Real.sqrt 2 = s at hs2 hs0 hsle hsge hb ⊢
  have hbb : a * a = 2 * (b * b) := by
    rw [← hb]
    nlinarith
  have h2b : s * a = 2 * b := by
    rw [← hb]
    nlinarith
  have hba : b ≤ a := by nlinarith
  have hab : a / 2 ≤ b := by nlinarith
  have hF : F a b b = s * a := by
    have e : a ^ 2 - b ^ 2 - b ^ 2 = 0 := by nlinarith
    simp only [F, e, max_self, zero_div, add_zero]
    linarith
  have hΦ : Φ₁ a b = s * a := by
    have e : a ^ 2 - b ^ 2 = b ^ 2 := by nlinarith
    simp only [Φ₁, e, Real.sqrt_sq hb0.le]
    linarith
  refine ⟨⟨⟨b, hb0.le, hF⟩, ?_⟩, hF, ⟨⟨b, ⟨hb0.le, hba⟩, hΦ⟩, ?_⟩, hΦ⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz0 : (0 : ℝ) ≤ z := hz
    have hm : 0 < max z (a / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hN : 0 ≤ max (a ^ 2 - b ^ 2 - z ^ 2) 0 := le_max_right _ _
    show s * a ≤ b + z + max (a ^ 2 - b ^ 2 - z ^ 2) 0 / max z (a / 2)
    rcases le_or_gt b z with hzb | hzb
    · have := div_nonneg hN hm.le
      linarith
    · have hmle : max z (a / 2) ≤ b + z := max_le (by linarith) (by linarith)
      have h1 : (b - z) * max z (a / 2) ≤ max (a ^ 2 - b ^ 2 - z ^ 2) 0 := by
        have h3 : (b - z) * max z (a / 2) ≤ (b - z) * (b + z) :=
          mul_le_mul_of_nonneg_left hmle (by linarith)
        have h4 : (b - z) * (b + z) ≤ max (a ^ 2 - b ^ 2 - z ^ 2) 0 := by
          refine le_trans (le_of_eq ?_) (le_max_left _ _)
          nlinarith
        linarith
      have h2 : b - z ≤ max (a ^ 2 - b ^ 2 - z ^ 2) 0 / max z (a / 2) := (le_div_iff₀ hm).mpr h1
      linarith
  · rintro _ ⟨z, ⟨hz0, hza⟩, rfl⟩
    show z + Real.sqrt (a ^ 2 - z ^ 2) ≤ s * a
    have hnn : 0 ≤ a ^ 2 - z ^ 2 := by nlinarith
    have ht0 := Real.sqrt_nonneg (a ^ 2 - z ^ 2)
    have ht2 : Real.sqrt (a ^ 2 - z ^ 2) * Real.sqrt (a ^ 2 - z ^ 2) = a ^ 2 - z ^ 2 :=
      Real.mul_self_sqrt hnn
    refine (mul_self_le_mul_self_iff (by linarith) (by positivity)).mpr ?_
    nlinarith [sq_nonneg (z - Real.sqrt (a ^ 2 - z ^ 2))]
