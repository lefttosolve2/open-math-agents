import OMAStatements.S_arxiv_2301_06318

open OMA.S_arxiv_2301_06318

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_06318.main := by
  intro V d x _ E ζ β hζ hβ
  constructor
  · intro u v h
    have hsum := h.2
    constructor <;> apply (le_div_iff₀ hβ).mpr <;>
      nlinarith [dist_nonneg (x := x u) (y := x v),
        mul_nonneg hβ.le (abs_nonneg (E u)),mul_nonneg hβ.le (abs_nonneg (E v)),
        mul_nonneg hβ.le (abs_nonneg (E u-E v))]
  · intro u v _ _
    have hsc : 0 ≤ β/ζ := (div_pos hβ hζ).le
    have hE (w : V) : β * E w / ζ = (β/ζ)*E w := by ring
    have hd : dist (ζ⁻¹ • x u) (ζ⁻¹ • x v) = dist (x u) (x v)/ζ := by
      simp only [dist_eq_norm, ← smul_sub, norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hζ.le),div_eq_mul_inv]
      ring
    unfold adjacent
    dsimp only
    rw [hd,hE,hE,← mul_sub,abs_mul,abs_mul,abs_mul,abs_of_nonneg hsc,one_mul]
    have he : dist (x u) (x v)/ζ + ((β/ζ)*|E u|+(β/ζ)*|E v|+(β/ζ)*|E u-E v|) =
        (dist (x u) (x v)+β*(|E u|+|E v|+|E u-E v|))/ζ := by ring
    rw [he,div_le_iff₀ hζ,one_mul]
