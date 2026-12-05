import OMAStatements.S_arxiv_2003_06676

namespace OMA.P_arxiv_2003_06676
open OMA.S_arxiv_2003_06676

private lemma norm_sub_half_norm_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : 0 ≤ T) :
    ‖T - ((‖T‖ / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)‖ ≤ ‖T‖ / 2 := by
  let S : H →L[ℂ] H := T - ((‖T‖ / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)
  have hT_sa : IsSelfAdjoint T := hT.isSelfAdjoint
  have hS_sa : IsSelfAdjoint S := by
    refine hT_sa.sub ?_
    rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have hS_sym : S.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS_sa
  have hquad : ∀ u : H, |(inner ℂ (S u) u).re| ≤ (‖T‖ / 2) * ‖u‖ ^ 2 := by
    intro u
    have hTu_re : 0 ≤ (inner ℂ (T u) u).re :=
      ((ContinuousLinearMap.nonneg_iff_isPositive T).mp hT).re_inner_nonneg_left u
    have hTu_le : (inner ℂ (T u) u).re ≤ ‖T‖ * ‖u‖ ^ 2 := by
      calc (inner ℂ (T u) u).re
          ≤ ‖inner ℂ (T u) u‖ := Complex.re_le_norm _
        _ ≤ ‖T u‖ * ‖u‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg u)
        _ = ‖T‖ * ‖u‖ ^ 2 := by ring
    have hSu_re : (inner ℂ (S u) u).re = (inner ℂ (T u) u).re - (‖T‖ / 2) * ‖u‖ ^ 2 := by
      have h1 : inner ℂ (S u) u =
          inner ℂ (T u) u - ((‖T‖ / 2 : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        simp only [S, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
          Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      rw [h1, Complex.sub_re]
      congr 1
      norm_cast
    rw [hSu_re, abs_le]
    constructor <;> linarith
  refine ContinuousLinearMap.opNorm_le_bound S (by positivity) fun x => ?_
  by_cases hSx : S x = 0
  · rw [hSx, norm_zero]
    positivity
  · have hSx_pos : 0 < ‖S x‖ := norm_pos_iff.mpr hSx
    let c : ℝ := ‖x‖ / ‖S x‖
    have hc_nn : 0 ≤ c := div_nonneg (norm_nonneg x) hSx_pos.le
    let y : H := (c : ℂ) • S x
    have hy_norm : ‖y‖ = ‖x‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_nn]
      dsimp only [c]
      exact div_mul_cancel₀ ‖x‖ hSx_pos.ne'
    have hpol : (inner ℂ (S (x + y)) (x + y)).re - (inner ℂ (S (x - y)) (x - y)).re =
        4 * (inner ℂ (S x) y).re := by
      have hsym_xy : inner ℂ (S y) x = starRingEnd ℂ (inner ℂ (S x) y) := by
        have h1 : inner ℂ (S y) x = inner ℂ y (S x) := hS_sym y x
        rw [h1, inner_conj_symm]
      have hre_sym : (inner ℂ (S y) x).re = (inner ℂ (S x) y).re := by
        rw [hsym_xy, Complex.conj_re]
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, Complex.add_re, Complex.sub_re, hre_sym]
      ring
    have hinner_xy : (inner ℂ (S x) y).re = ‖x‖ * ‖S x‖ := by
      have h1 : inner ℂ (S x) y = (c : ℂ) * ((‖S x‖ ^ 2 : ℝ) : ℂ) := by
        simp only [y, inner_smul_right, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      rw [h1]
      have hre : ((c : ℂ) * ((‖S x‖ ^ 2 : ℝ) : ℂ)).re = c * ‖S x‖ ^ 2 := by norm_cast
      rw [hre]
      dsimp only [c]
      field_simp [hSx_pos.ne']
    have hpara : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
      have hp := parallelogram_law_with_norm (𝕜 := ℂ) x y
      rw [hy_norm] at hp
      nlinarith
    have hle1 : (inner ℂ (S (x + y)) (x + y)).re ≤ (‖T‖ / 2) * ‖x + y‖ ^ 2 :=
      (le_abs_self _).trans (hquad (x + y))
    have hle2 : -((inner ℂ (S (x - y)) (x - y)).re) ≤ (‖T‖ / 2) * ‖x - y‖ ^ 2 :=
      (neg_le_abs _).trans (hquad (x - y))
    have h4 : 4 * (‖x‖ * ‖S x‖) ≤ 4 * ((‖T‖ / 2) * ‖x‖ ^ 2) := by
      have hsum : (inner ℂ (S (x + y)) (x + y)).re - (inner ℂ (S (x - y)) (x - y)).re ≤
          (‖T‖ / 2) * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by linarith
      rw [hpol, hinner_xy, hpara] at hsum
      linarith
    by_cases hx0 : ‖x‖ = 0
    · have : x = 0 := norm_eq_zero.mp hx0
      rw [this, map_zero, norm_zero, mul_zero]
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      nlinarith

theorem solution : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B C : H →L[ℂ] H), 0 ≤ B →
    ‖B * C - C * B‖ ≤ ‖B‖ * ‖C‖ ∧ (0 ≤ C → ‖B * C - C * B‖ ≤ ‖B‖ * ‖C‖ / 2) := by
  intro H _ _ _ B C hB
  set B' : H →L[ℂ] H := B - ((‖B‖ / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)
  have hB'_norm : ‖B'‖ ≤ ‖B‖ / 2 := norm_sub_half_norm_le B hB
  have hcommB : B * C - C * B = B' * C - C * B' := by
    dsimp only [B']
    rw [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
    abel
  constructor
  · rw [hcommB]
    calc ‖B' * C - C * B'‖
        ≤ ‖B' * C‖ + ‖C * B'‖ := norm_sub_le _ _
      _ ≤ ‖B'‖ * ‖C‖ + ‖C‖ * ‖B'‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (‖B‖ / 2) * ‖C‖ + ‖C‖ * (‖B‖ / 2) :=
          add_le_add (mul_le_mul_of_nonneg_right hB'_norm (norm_nonneg C))
            (mul_le_mul_of_nonneg_left hB'_norm (norm_nonneg C))
      _ = ‖B‖ * ‖C‖ := by ring
  · intro hC
    set C' : H →L[ℂ] H := C - ((‖C‖ / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)
    have hC'_norm : ‖C'‖ ≤ ‖C‖ / 2 := norm_sub_half_norm_le C hC
    have hcommBC : B * C - C * B = B' * C' - C' * B' := by
      calc B * C - C * B
          = B' * C - C * B' := hcommB
        _ = (B' * C - ((‖C‖ / 2 : ℝ) : ℂ) • B') - (C * B' - ((‖C‖ / 2 : ℝ) : ℂ) • B') :=
            (sub_sub_sub_cancel_right _ _ _).symm
        _ = B' * C' - C' * B' := by
            have h1 : B' * C' = B' * C - ((‖C‖ / 2 : ℝ) : ℂ) • B' := by
              change B' * (C - ((‖C‖ / 2 : ℝ) : ℂ) • 1) = _
              rw [mul_sub, Algebra.mul_smul_comm, mul_one]
            have h2 : C' * B' = C * B' - ((‖C‖ / 2 : ℝ) : ℂ) • B' := by
              change (C - ((‖C‖ / 2 : ℝ) : ℂ) • 1) * B' = _
              rw [sub_mul, Algebra.smul_mul_assoc, one_mul]
            rw [h1, h2]
    rw [hcommBC]
    calc ‖B' * C' - C' * B'‖
        ≤ ‖B' * C'‖ + ‖C' * B'‖ := norm_sub_le _ _
      _ ≤ ‖B'‖ * ‖C'‖ + ‖C'‖ * ‖B'‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (‖B‖ / 2) * (‖C‖ / 2) + (‖C‖ / 2) * (‖B‖ / 2) :=
          add_le_add (mul_le_mul hB'_norm hC'_norm (norm_nonneg C') (by positivity))
            (mul_le_mul hC'_norm hB'_norm (norm_nonneg B') (by positivity))
      _ = ‖B‖ * ‖C‖ / 2 := by ring

end OMA.P_arxiv_2003_06676

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_06676.main := OMA.P_arxiv_2003_06676.solution
