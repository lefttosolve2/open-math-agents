import OMAStatements.S_arxiv_2301_06318

open OMA.S_arxiv_2301_06318

namespace OMA.P_arxiv_2301_06318
end OMA.P_arxiv_2301_06318

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_06318.main := by
  intro V d x _ E ζ β hζ hβ
  refine ⟨?_, ?_⟩
  · rintro u v ⟨_, h⟩
    have h1 := dist_nonneg (x := x u) (y := x v)
    have h2 := mul_nonneg hβ.le (abs_nonneg (E u))
    have h3 := mul_nonneg hβ.le (abs_nonneg (E v))
    have h4 := mul_nonneg hβ.le (abs_nonneg (E u - E v))
    constructor <;> rw [le_div_iff₀ hβ] <;> nlinarith
  · intro u v _ _
    unfold adjacent
    refine and_congr Iff.rfl ?_
    have e1 : ∀ t : ℝ, |β * t / ζ| = β * |t| / ζ := by
      intro t
      rw [abs_div, abs_mul, abs_of_pos hβ, abs_of_pos hζ]
    have e2 : β * E u / ζ - β * E v / ζ = β * (E u - E v) / ζ := by ring
    have e3 : dist (ζ⁻¹ • x u) (ζ⁻¹ • x v) = ζ⁻¹ * dist (x u) (x v) := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hζ)]
    show _ ↔ dist (ζ⁻¹ • x u) (ζ⁻¹ • x v)
      + 1 * (|β * E u / ζ| + |β * E v / ζ| + |β * E u / ζ - β * E v / ζ|) ≤ 1
    rw [e2, e1, e1, e1, e3]
    have e4 : ζ⁻¹ * dist (x u) (x v)
        + 1 * (β * |E u| / ζ + β * |E v| / ζ + β * |E u - E v| / ζ)
        = (dist (x u) (x v) + β * (|E u| + |E v| + |E u - E v|)) / ζ := by
      field_simp
    rw [e4, div_le_one hζ]
