import OMAStatements.S_arxiv_2301_06318

-- Problem: arxiv-2301.06318
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_06318.main := by
  intro V d x _ E ζ β hζ hβ
  refine ⟨fun u v h => ?_, fun u v _ _ => ?_⟩
  · obtain ⟨_, h2⟩ := h
    have hd := dist_nonneg (x := x u) (y := x v)
    have a1 := mul_nonneg hβ.le (abs_nonneg (E u))
    have a2 := mul_nonneg hβ.le (abs_nonneg (E v))
    have a3 := mul_nonneg hβ.le (abs_nonneg (E u - E v))
    constructor
    · rw [le_div_iff₀ hβ]; nlinarith
    · rw [le_div_iff₀ hβ]; nlinarith
  · show (u ≠ v ∧ dist (x u) (x v) + β * (|E u| + |E v| + |E u - E v|) ≤ ζ) ↔ (u ≠ v ∧ dist (ζ⁻¹ • x u) (ζ⁻¹ • x v) + 1 * (|β * E u / ζ| + |β * E v / ζ| + |β * E u / ζ - β * E v / ζ|) ≤ 1)
    refine and_congr_right fun _ => ?_
    have e1 : dist (ζ⁻¹ • x u) (ζ⁻¹ • x v) = ζ⁻¹ * dist (x u) (x v) := by
      rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hζ.le)]
    have e2 : ∀ w, |β * E w / ζ| = β * |E w| / ζ := by
      intro w
      rw [abs_div, abs_mul, abs_of_pos hβ, abs_of_pos hζ]
    have e3 : |β * E u / ζ - β * E v / ζ| = β * |E u - E v| / ζ := by
      rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hβ, abs_of_pos hζ]
    have e4 : ζ⁻¹ * dist (x u) (x v) + 1 * (β * |E u| / ζ + β * |E v| / ζ + β * |E u - E v| / ζ) = (dist (x u) (x v) + β * (|E u| + |E v| + |E u - E v|)) / ζ := by ring
    rw [e1, e2, e2, e3, e4, div_le_one hζ]
