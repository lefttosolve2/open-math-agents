import OMAReductions.R_riemannZeta_simple_prop_lt_R2

noncomputable def OMA_rz_err (a b : ℕ) (T : ℝ) : ℝ :=
  if ZetaZeros.N riemannZeta T (2 * T) = 0 then 0
  else max ((a : ℝ) / (b : ℝ) - (ZetaZeros.Ns riemannZeta T (2 * T) : ℝ)
    / (ZetaZeros.N riemannZeta T (2 * T) : ℝ)) 0

lemma OMA_rz_err_zero (a b : ℕ) (T : ℝ) (h : ZetaZeros.N riemannZeta T (2 * T) = 0) :
    OMA_rz_err a b T = 0 := by
  unfold OMA_rz_err
  rw [if_pos h]

lemma OMA_rz_err_ne (a b : ℕ) (T : ℝ) (h : ZetaZeros.N riemannZeta T (2 * T) ≠ 0) :
    OMA_rz_err a b T = max ((a : ℝ) / (b : ℝ) - (ZetaZeros.Ns riemannZeta T (2 * T) : ℝ)
      / (ZetaZeros.N riemannZeta T (2 * T) : ℝ)) 0 := by
  unfold OMA_rz_err
  rw [if_neg h]

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_lt_R2.H1 := by
  rintro ⟨a, b, hb, hab, h⟩
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  refine ⟨(a : ℝ) / (b : ℝ), hab, OMA_rz_err a b, ?_, ?_⟩
  · refine (Asymptotics.isLittleO_one_iff ℝ).2 ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨T₀, hT₀⟩ := h (j + 1) (by omega)
    refine ⟨T₀, fun T hT => ?_⟩
    rw [Real.dist_eq, sub_zero]
    by_cases hN : ZetaZeros.N riemannZeta T (2 * T) = 0
    · rw [OMA_rz_err_zero a b T hN, abs_zero]
      exact hε
    · rw [OMA_rz_err_ne a b T hN]
      have hNpos : (0 : ℝ) < (ZetaZeros.N riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      have key : ((j : ℝ) + 1) * (a : ℝ) * (ZetaZeros.N riemannZeta T (2 * T) : ℝ)
          ≤ ((j : ℝ) + 1) * (b : ℝ) * (ZetaZeros.Ns riemannZeta T (2 * T) : ℝ)
            + (b : ℝ) * (ZetaZeros.N riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast hT₀ T hT
      have hbound : (a : ℝ) / (b : ℝ) - (ZetaZeros.Ns riemannZeta T (2 * T) : ℝ)
          / (ZetaZeros.N riemannZeta T (2 * T) : ℝ) ≤ 1 / ((j : ℝ) + 1) := by
        rw [div_sub_div _ _ hb'.ne' hNpos.ne',
          div_le_div_iff₀ (mul_pos hb' hNpos) (by positivity)]
        linarith
      rw [abs_of_nonneg (le_max_right _ _)]
      exact lt_of_le_of_lt (max_le hbound (by positivity)) hj
  · intro T hT
    by_cases hN : ZetaZeros.N riemannZeta T (2 * T) = 0
    · rw [hN, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    · rw [OMA_rz_err_ne a b T hN]
      have hNpos : (0 : ℝ) < (ZetaZeros.N riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      have hle : (a : ℝ) / (b : ℝ) - max ((a : ℝ) / (b : ℝ)
            - (ZetaZeros.Ns riemannZeta T (2 * T) : ℝ)
            / (ZetaZeros.N riemannZeta T (2 * T) : ℝ)) 0
          ≤ (ZetaZeros.Ns riemannZeta T (2 * T) : ℝ)
            / (ZetaZeros.N riemannZeta T (2 * T) : ℝ) := by
        have := le_max_left ((a : ℝ) / (b : ℝ) - (ZetaZeros.Ns riemannZeta T (2 * T) : ℝ)
          / (ZetaZeros.N riemannZeta T (2 * T) : ℝ)) 0
        linarith
      calc ((a : ℝ) / (b : ℝ) - max ((a : ℝ) / (b : ℝ)
              - (ZetaZeros.Ns riemannZeta T (2 * T) : ℝ)
              / (ZetaZeros.N riemannZeta T (2 * T) : ℝ)) 0)
            * (ZetaZeros.N riemannZeta T (2 * T) : ℝ)
          ≤ (ZetaZeros.Ns riemannZeta T (2 * T) : ℝ) / (ZetaZeros.N riemannZeta T (2 * T) : ℝ)
            * (ZetaZeros.N riemannZeta T (2 * T) : ℝ) :=
            mul_le_mul_of_nonneg_right hle hNpos.le
        _ = (ZetaZeros.Ns riemannZeta T (2 * T) : ℝ) := div_mul_cancel₀ _ hNpos.ne'
