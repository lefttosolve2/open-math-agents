import OMAStatements.S_arxiv_2109_09042

open scoped ENNReal
open OMA.S_arxiv_2109_09042

private lemma variation_le_mul {M X Y : Type*} [CStarAlgebra M]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (p : ℝ) (hp : 1 ≤ p) (V : M →L[ℂ] (Y →L[ℂ] Y))
    (S : Y →L[ℂ] X) (T : X →L[ℂ] Y) (U : M →L[ℂ] (X →L[ℂ] X))
    (hU : ∀ a x, U a x = S (V a (T x))) (P : M) :
    variation p U P ≤ ↑‖S‖₊ * variation p V P * ↑‖T‖₊ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpinv : 0 ≤ p⁻¹ := inv_nonneg.mpr hp0.le
  refine iSup_le fun x => iSup_le fun O => ?_
  by_cases hT : ‖T‖ = 0
  · have hTx : ∀ l, U (branch O l P) x.val = 0 := by
      intro l
      have hx0 : T x.val = 0 := by
        rw [← norm_eq_zero]
        have := ContinuousLinearMap.le_opNorm T x.val
        rw [hT, zero_mul] at this
        exact le_antisymm this (norm_nonneg _)
      rw [hU, hx0, map_zero, map_zero]
    simp only [hTx, nnnorm_zero, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hp0,
      Finset.sum_const_zero, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp0), zero_le]
  · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hT)
    let y : Y := (‖T‖⁻¹ : ℂ) • T x.val
    have hy : ‖y‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTpos.le]
      calc ‖T‖⁻¹ * ‖T x.val‖
          ≤ ‖T‖⁻¹ * (‖T‖ * ‖x.val‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm x.val) (inv_nonneg.mpr hTpos.le)
        _ = ‖x.val‖ := by rw [← mul_assoc, inv_mul_cancel₀ hT, one_mul]
        _ ≤ 1 := x.prop
    have hterm : ∀ l : List ℕ,
        (↑‖U (branch O l P) x.val‖₊ : ℝ≥0∞) ^ p ≤
          (↑‖S‖₊ * ↑‖T‖₊) ^ p * (↑‖V (branch O l P) y‖₊ : ℝ≥0∞) ^ p := by
      intro l
      have hU_eq : U (branch O l P) x.val = (‖T‖ : ℂ) • S (V (branch O l P) y) := by
        rw [hU]
        have hTx : T x.val = (‖T‖ : ℂ) • y := by
          simp only [y, smul_smul]
          rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hT), one_smul]
        rw [hTx, map_smul, map_smul]
      have hnorm : (↑‖U (branch O l P) x.val‖₊ : ℝ≥0∞) ≤
          (↑‖S‖₊ * ↑‖T‖₊) * (↑‖V (branch O l P) y‖₊ : ℝ≥0∞) := by
        rw [hU_eq]
        have hnn : ‖(‖T‖ : ℂ) • S (V (branch O l P) y)‖₊ ≤
            ‖S‖₊ * ‖T‖₊ * ‖V (branch O l P) y‖₊ := by
          change (‖(‖T‖ : ℂ) • S (V (branch O l P) y)‖ : ℝ) ≤
            (‖S‖₊ : ℝ) * (‖T‖₊ : ℝ) * (‖V (branch O l P) y‖₊ : ℝ)
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hTpos.le]
          simp only [coe_nnnorm]
          calc ‖T‖ * ‖S (V (branch O l P) y)‖
              ≤ ‖T‖ * (‖S‖ * ‖V (branch O l P) y‖) :=
                mul_le_mul_of_nonneg_left (S.le_opNorm _) hTpos.le
            _ = ‖S‖ * ‖T‖ * ‖V (branch O l P) y‖ := by ring
        exact_mod_cast hnn
      calc (↑‖U (branch O l P) x.val‖₊ : ℝ≥0∞) ^ p
          ≤ ((↑‖S‖₊ * ↑‖T‖₊) * ↑‖V (branch O l P) y‖₊) ^ p :=
            ENNReal.rpow_le_rpow hnorm hp0.le
        _ = (↑‖S‖₊ * ↑‖T‖₊) ^ p * (↑‖V (branch O l P) y‖₊ : ℝ≥0∞) ^ p :=
            ENNReal.mul_rpow_of_nonneg _ _ hp0.le
    have hsum : ∑ l ∈ terminal O, (↑‖U (branch O l P) x.val‖₊ : ℝ≥0∞) ^ p ≤
        (↑‖S‖₊ * ↑‖T‖₊) ^ p *
          ∑ l ∈ terminal O, (↑‖V (branch O l P) y‖₊ : ℝ≥0∞) ^ p := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => hterm l
    have hrpow : (∑ l ∈ terminal O, (↑‖U (branch O l P) x.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ ≤
        (↑‖S‖₊ * ↑‖T‖₊) *
          (∑ l ∈ terminal O, (↑‖V (branch O l P) y‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ := by
      calc (∑ l ∈ terminal O, (↑‖U (branch O l P) x.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹
          ≤ ((↑‖S‖₊ * ↑‖T‖₊) ^ p *
              ∑ l ∈ terminal O, (↑‖V (branch O l P) y‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ :=
            ENNReal.rpow_le_rpow hsum hpinv
        _ = ((↑‖S‖₊ * ↑‖T‖₊) ^ p) ^ p⁻¹ *
              (∑ l ∈ terminal O, (↑‖V (branch O l P) y‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ :=
            ENNReal.mul_rpow_of_nonneg _ _ hpinv
        _ = (↑‖S‖₊ * ↑‖T‖₊) *
              (∑ l ∈ terminal O, (↑‖V (branch O l P) y‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ := by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one]
    have hvar : (∑ l ∈ terminal O, (↑‖V (branch O l P) y‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ ≤
        variation p V P := by
      unfold variation
      exact le_iSup_of_le ⟨y, hy⟩ (le_iSup_of_le O le_rfl)
    calc (∑ l ∈ terminal O, (↑‖U (branch O l P) x.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹
        ≤ (↑‖S‖₊ * ↑‖T‖₊) *
            (∑ l ∈ terminal O, (↑‖V (branch O l P) y‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ := hrpow
      _ ≤ (↑‖S‖₊ * ↑‖T‖₊) * variation p V P := mul_le_mul_of_nonneg_left hvar zero_le
      _ = ↑‖S‖₊ * variation p V P * ↑‖T‖₊ := by rw [mul_assoc, mul_comm (↑‖T‖₊) (variation p V P), ← mul_assoc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09042.main := by
  intro M X Y _ _ _ _ _ _ _ _ p hp V hV S T U hU P hP
  have hle := variation_le_mul p hp V S T U hU P
  refine ⟨lt_of_le_of_lt hle ?_, hle⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (hV P hP)) ENNReal.coe_lt_top
