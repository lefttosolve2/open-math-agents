import OMAStatements.S_mo_468368

-- Credit: @Oceanswave

/-!
# Positive norm–spectral-radius gap for bounded operators (MathOverflow 468368)

For a bounded linear operator `A` on a complex Hilbert space `H`:
- If `0 < n` and `‖A ^ n‖ < ‖A‖ ^ n`, write `n = m + 1`. Since `‖(1 : H →L[ℂ] H)‖ ≤ 1`,
  `spectrum.spectralRadius_le_pow_nnnorm_pow_one_div` gives
  `(spectralRadius ℂ A).toReal ≤ ‖A ^ n‖ ^ (1 / n : ℝ) < (‖A‖ ^ n) ^ (1 / n : ℝ) = ‖A‖`.
- Conversely, if `‖A ^ n‖ ≥ ‖A‖ ^ n` for all `n ≥ 1`, combining with submultiplicativity
  `‖A ^ n‖ ≤ ‖A‖ ^ n` yields `‖A ^ n‖ ^ (1 / n : ℝ) = ‖A‖` for every `n ≥ 1`.
  Gelfand's formula (`spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius`) then
  implies `spectralRadius ℂ A = ENNReal.ofReal ‖A‖`, so `(spectralRadius ℂ A).toReal = ‖A‖`.
-/

namespace OMA.P_mo_468368

open Filter Topology
open scoped ENNReal NNReal

private lemma rpow_pow_inv_nat {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    (x ^ n) ^ (1 / (n : ℝ)) = x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hn', Real.rpow_one]

private lemma gap_iff (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) :
    0 < ‖A‖ - (spectralRadius ℂ A).toReal ↔
      ∃ n : ℕ, 0 < n ∧ ‖A ^ n‖ < ‖A‖ ^ n := by
  constructor
  · intro hgap
    by_contra hno
    push Not at hno
    have heq : ∀ n : ℕ, 1 ≤ n →
        ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ))) = ENNReal.ofReal ‖A‖ := by
      intro n hn
      have hpos : 0 < n := by omega
      have hnorm : ‖A ^ n‖ = ‖A‖ ^ n := le_antisymm (norm_pow_le' A hpos) (hno n hpos)
      rw [hnorm, rpow_pow_inv_nat (norm_nonneg A) hpos]
    have ht1 := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
    have ht2 : Tendsto (fun n : ℕ => ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ))))
        atTop (𝓝 (ENNReal.ofReal ‖A‖)) :=
      tendsto_atTop_of_eventually_const (i₀ := 1) heq
    have hsr : spectralRadius ℂ A = ENNReal.ofReal ‖A‖ := tendsto_nhds_unique ht1 ht2
    have hsr_real : (spectralRadius ℂ A).toReal = ‖A‖ := by
      rw [hsr, ENNReal.toReal_ofReal (norm_nonneg A)]
    linarith
  · rintro ⟨n, hn, hlt⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hinv_pos : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := one_div_pos.mpr hm_pos
    have h1le_nn : ‖(1 : H →L[ℂ] H)‖₊ ≤ 1 := by
      exact_mod_cast (show ‖(1 : H →L[ℂ] H)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)
    have h1le : (‖(1 : H →L[ℂ] H)‖₊ : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_one_iff.mpr h1le_nn
    have h1pow : (‖(1 : H →L[ℂ] H)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1)) ≤ 1 := by
      calc
        (‖(1 : H →L[ℂ] H)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1))
            ≤ (1 : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1)) :=
              ENNReal.rpow_le_rpow h1le (by positivity)
        _ = 1 := ENNReal.one_rpow _
    have hsr_le : spectralRadius ℂ A ≤
        ENNReal.ofReal (‖A ^ (m + 1)‖ ^ (1 / ((m + 1 : ℕ) : ℝ))) := by
      have hspec := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A m
      have hconv : (‖A ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1)) =
          ENNReal.ofReal (‖A ^ (m + 1)‖ ^ (1 / ((m + 1 : ℕ) : ℝ))) := by
        rw [Nat.cast_succ, ← ENNReal.coe_rpow_of_nonneg _ (by positivity),
          ← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow, coe_nnnorm]
      calc
        spectralRadius ℂ A
            ≤ (‖A ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1)) *
                (‖(1 : H →L[ℂ] H)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1)) := hspec
        _ ≤ (‖A ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1)) * 1 :=
              mul_le_mul' le_rfl h1pow
        _ = ENNReal.ofReal (‖A ^ (m + 1)‖ ^ (1 / ((m + 1 : ℕ) : ℝ))) := by
              rw [mul_one, hconv]
    have hsr_real : (spectralRadius ℂ A).toReal ≤
        ‖A ^ (m + 1)‖ ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
      calc
        (spectralRadius ℂ A).toReal
            ≤ (ENNReal.ofReal (‖A ^ (m + 1)‖ ^ (1 / ((m + 1 : ℕ) : ℝ)))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hsr_le
        _ = ‖A ^ (m + 1)‖ ^ (1 / ((m + 1 : ℕ) : ℝ)) :=
              ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
    have hstrict : ‖A ^ (m + 1)‖ ^ (1 / ((m + 1 : ℕ) : ℝ)) < ‖A‖ := by
      calc
        ‖A ^ (m + 1)‖ ^ (1 / ((m + 1 : ℕ) : ℝ))
            < (‖A‖ ^ (m + 1)) ^ (1 / ((m + 1 : ℕ) : ℝ)) :=
              Real.rpow_lt_rpow (norm_nonneg _) hlt hinv_pos
        _ = ‖A‖ := rpow_pow_inv_nat (norm_nonneg A) (Nat.succ_pos m)
    linarith

end OMA.P_mo_468368

theorem OMA.solution : type_of% @OMA.S_mo_468368.main :=
  OMA.P_mo_468368.gap_iff
