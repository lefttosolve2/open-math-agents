import OMAStatements.S_arxiv_2301_06318
import Mathlib

open OMA.S_arxiv_2301_06318

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_06318.main := by
  intro V d x _ E ζ β hζ hβ
  refine ⟨?_, ?_⟩
  · rintro u v ⟨_, h⟩
    have h0 := dist_nonneg (x := x u) (y := x v)
    have h1 := abs_nonneg (E u)
    have h2 := abs_nonneg (E v)
    have h3 := abs_nonneg (E u - E v)
    constructor
    · rw [le_div_iff₀ hβ]; nlinarith
    · rw [le_div_iff₀ hβ]; nlinarith
  · intro u v _ _
    unfold adjacent
    have hd : dist (ζ⁻¹ • x u) (ζ⁻¹ • x v) = ζ⁻¹ * dist (x u) (x v) := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hζ)]
    have ha : ∀ w, |β * E w / ζ| = β / ζ * |E w| := by
      intro w
      rw [mul_div_right_comm, abs_mul, abs_of_pos (div_pos hβ hζ)]
    have hb : |β * E u / ζ - β * E v / ζ| = β / ζ * |E u - E v| := by
      rw [show β * E u / ζ - β * E v / ζ = β / ζ * (E u - E v) by ring, abs_mul,
        abs_of_pos (div_pos hβ hζ)]
    rw [hd, ha, ha, hb]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨hne, ?_⟩
      rw [← sub_nonneg] at h ⊢
      have : 1 - (ζ⁻¹ * dist (x u) (x v) + 1 * (β / ζ * |E u| + β / ζ * |E v| + β / ζ * |E u - E v|))
          = ζ⁻¹ * (ζ - (dist (x u) (x v) + β * (|E u| + |E v| + |E u - E v|))) := by
        field_simp
      rw [this]
      exact mul_nonneg (inv_nonneg.mpr hζ.le) h
    · rintro ⟨hne, h⟩
      refine ⟨hne, ?_⟩
      rw [← sub_nonneg] at h ⊢
      have : 1 - (ζ⁻¹ * dist (x u) (x v) + 1 * (β / ζ * |E u| + β / ζ * |E v| + β / ζ * |E u - E v|))
          = ζ⁻¹ * (ζ - (dist (x u) (x v) + β * (|E u| + |E v| + |E u - E v|))) := by
        field_simp
      rw [this] at h
      have := mul_nonneg hζ.le h
      rwa [← mul_assoc, mul_inv_cancel₀ hζ.ne', one_mul] at this
