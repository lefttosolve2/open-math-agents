import OMAStatements.S_arxiv_2109_09042
import Mathlib

/-!
# Proof of arXiv:2109.09042 Proposition 4.6: Compression preserves bounded quantum p-variation

Given a compression `U a x = S (V a (T x))` of a bounded quantum `p`-variation map `V`
along bounded linear operators `S` and `T` (`1 ≤ p`), we show for every orthogonal tree `Tr`
and unit vector `x : X` that normalizing `T x` by `‖T‖⁻¹` yields a unit vector `y : Y`
with `‖U a x‖₊ ≤ ‖S‖₊ * ‖T‖₊ * ‖V a y‖₊`, hence `variation p U P ≤ ‖S‖₊ * variation p V P * ‖T‖₊ < ⊤`.
-/

namespace OMA.Arxiv210909042

open scoped ENNReal
open OMA.S_arxiv_2109_09042

private lemma variation_le_of_compression
    {M X Y : Type*} [CStarAlgebra M] [WStarAlgebra M]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (p : ℝ) (hp : 1 ≤ p) (V : M →L[ℂ] (Y →L[ℂ] Y))
    (S : Y →L[ℂ] X) (T : X →L[ℂ] Y) (U : M →L[ℂ] (X →L[ℂ] X))
    (hU : ∀ a x, U a x = S (V a (T x))) (P : M) :
    variation p U P ≤ ↑‖S‖₊ * variation p V P * ↑‖T‖₊ := by
  have hp_pos : 0 < p := by linarith
  have hp_nonneg : 0 ≤ p := hp_pos.le
  have hp_inv_nonneg : 0 ≤ p⁻¹ := inv_nonneg.mpr hp_nonneg
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hp_inv_ne : p⁻¹ ≠ 0 := inv_ne_zero hp_ne
  unfold variation
  refine iSup₂_le ?_
  intro x Tr
  by_cases hT0 : ‖T‖ = 0
  · have hterm : ∀ l ∈ terminal Tr, (↑‖U (branch Tr l P) x.val‖₊ : ℝ≥0∞) ^ p = 0 := by
      intro l _
      have hTx : T x.val = 0 := by
        rw [← norm_le_zero_iff]
        calc
          ‖T x.val‖ ≤ ‖T‖ * ‖x.val‖ := T.le_opNorm x.val
          _ = 0 := by rw [hT0, zero_mul]
      have hU0 : U (branch Tr l P) x.val = 0 := by
        rw [hU, hTx, map_zero, map_zero]
      simp [hU0, hp_pos]
    rw [Finset.sum_eq_zero hterm, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp_pos)]
    exact zero_le
  · have hT_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
    let yVal : Y := ((‖T‖⁻¹ : ℝ) : ℂ) • T x.val
    have hy_norm : ‖yVal‖ ≤ 1 := by
      dsimp [yVal]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg T))]
      calc
        ‖T‖⁻¹ * ‖T x.val‖ ≤ ‖T‖⁻¹ * (‖T‖ * ‖x.val‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm x.val) (inv_nonneg.mpr (norm_nonneg T))
        _ ≤ ‖T‖⁻¹ * (‖T‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x.property (norm_nonneg T))
            (inv_nonneg.mpr (norm_nonneg T))
        _ = 1 := by rw [mul_one, inv_mul_cancel₀ hT0]
    let y : {y : Y // ‖y‖ ≤ 1} := ⟨yVal, hy_norm⟩
    have hTx : T x.val = ((‖T‖ : ℝ) : ℂ) • y.val := by
      dsimp [y, yVal]
      rw [smul_smul, mul_inv_cancel₀ hT0, one_smul]
    have hpt : ∀ l : List ℕ,
        (↑‖U (branch Tr l P) x.val‖₊ : ℝ≥0∞) ≤
          (↑‖S‖₊ * ↑‖T‖₊ : ℝ≥0∞) * (↑‖V (branch Tr l P) y.val‖₊ : ℝ≥0∞) := by
      intro l
      have hreal : ‖U (branch Tr l P) x.val‖ ≤ ‖S‖ * ‖T‖ * ‖V (branch Tr l P) y.val‖ := by
        rw [hU, hTx, map_smul, map_smul, norm_smul]
        simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg T)]
        calc
          ‖T‖ * ‖S (V (branch Tr l P) y.val)‖ ≤ ‖T‖ * (‖S‖ * ‖V (branch Tr l P) y.val‖) :=
            mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg T)
          _ = ‖S‖ * ‖T‖ * ‖V (branch Tr l P) y.val‖ := by ring
      have hnn : ‖U (branch Tr l P) x.val‖₊ ≤ ‖S‖₊ * ‖T‖₊ * ‖V (branch Tr l P) y.val‖₊ := by
        rw [← NNReal.coe_le_coe]
        simpa [NNReal.coe_mul, coe_nnnorm] using hreal
      exact_mod_cast hnn
    have hsum : (∑ l ∈ terminal Tr, (↑‖U (branch Tr l P) x.val‖₊ : ℝ≥0∞) ^ p) ≤
        (↑‖S‖₊ * ↑‖T‖₊ : ℝ≥0∞) ^ p *
          ∑ l ∈ terminal Tr, (↑‖V (branch Tr l P) y.val‖₊ : ℝ≥0∞) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro l _
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp_nonneg]
      exact ENNReal.rpow_le_rpow (hpt l) hp_nonneg
    have hpow : (∑ l ∈ terminal Tr, (↑‖U (branch Tr l P) x.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ ≤
        (↑‖S‖₊ * ↑‖T‖₊ : ℝ≥0∞) *
          (∑ l ∈ terminal Tr, (↑‖V (branch Tr l P) y.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ := by
      calc
        (∑ l ∈ terminal Tr, (↑‖U (branch Tr l P) x.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹
          ≤ ((↑‖S‖₊ * ↑‖T‖₊ : ℝ≥0∞) ^ p *
              ∑ l ∈ terminal Tr, (↑‖V (branch Tr l P) y.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ :=
            ENNReal.rpow_le_rpow hsum hp_inv_nonneg
        _ = ((↑‖S‖₊ * ↑‖T‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ *
              (∑ l ∈ terminal Tr, (↑‖V (branch Tr l P) y.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ :=
            ENNReal.mul_rpow_of_nonneg _ _ hp_inv_nonneg
        _ = (↑‖S‖₊ * ↑‖T‖₊ : ℝ≥0∞) *
              (∑ l ∈ terminal Tr, (↑‖V (branch Tr l P) y.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ := by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp_ne, ENNReal.rpow_one]
    have hsup : (∑ l ∈ terminal Tr, (↑‖V (branch Tr l P) y.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ ≤
        ⨆ y' : {y : Y // ‖y‖ ≤ 1}, ⨆ Tr' : OrthogonalTree M,
          (∑ l ∈ terminal Tr', (↑‖V (branch Tr' l P) y'.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ :=
      le_trans
        (le_iSup (fun Tr' : OrthogonalTree M =>
          (∑ l ∈ terminal Tr', (↑‖V (branch Tr' l P) y.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹) Tr)
        (le_iSup (fun y' : {y : Y // ‖y‖ ≤ 1} => ⨆ Tr' : OrthogonalTree M,
          (∑ l ∈ terminal Tr', (↑‖V (branch Tr' l P) y'.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹) y)
    calc
      (∑ l ∈ terminal Tr, (↑‖U (branch Tr l P) x.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹
        ≤ (↑‖S‖₊ * ↑‖T‖₊ : ℝ≥0∞) *
            (∑ l ∈ terminal Tr, (↑‖V (branch Tr l P) y.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ := hpow
      _ ≤ (↑‖S‖₊ * ↑‖T‖₊ : ℝ≥0∞) *
            ⨆ y' : {y : Y // ‖y‖ ≤ 1}, ⨆ Tr' : OrthogonalTree M,
              (∑ l ∈ terminal Tr', (↑‖V (branch Tr' l P) y'.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ :=
          by gcongr
      _ = ↑‖S‖₊ *
            (⨆ y' : {y : Y // ‖y‖ ≤ 1}, ⨆ Tr' : OrthogonalTree M,
              (∑ l ∈ terminal Tr', (↑‖V (branch Tr' l P) y'.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹) *
            ↑‖T‖₊ := by ac_rfl

end OMA.Arxiv210909042

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09042.main := by
  intro M X Y _ _ _ _ _ _ _ _ p hp V hV S T U hU P hP
  have hle := OMA.Arxiv210909042.variation_le_of_compression p hp V S T U hU P
  refine ⟨?_, hle⟩
  calc
    OMA.S_arxiv_2109_09042.variation p U P
      ≤ ↑‖S‖₊ * OMA.S_arxiv_2109_09042.variation p V P * ↑‖T‖₊ := hle
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (hV P hP))
        ENNReal.coe_lt_top
