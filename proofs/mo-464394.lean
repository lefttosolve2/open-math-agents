import OMAStatements.S_mo_464394
import Mathlib

/-! Source: https://mathoverflow.net/questions/464394
Proof credit: @marcusbuffett (statement); local proof contribution.
-/

open scoped BigOperators
open OMA.S_mo_464394

private def counterF (_x : ℝ × ℝ × ℝ) : ℝ := 0
private def counterG (x : ℝ × ℝ × ℝ) : ℝ := x.1
private noncomputable def counterApprox (h : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  if h ^ 2 * x.2.1 ^ 2 ≤ 1 then x.1 * x.2.1 ^ 2 * h ^ 4 else x.1 * h ^ 2

theorem OMA.solution : type_of% @OMA.S_mo_464394.main := by
    constructor
    · intro A F approx c x h K hh hrem
      have hhalf : 0 < h / 2 := by linarith
      have hhalf_le : h / 2 ≤ h := by linarith
      have hrhalf := hrem (h / 2) hhalf hhalf_le
      have hrfull := hrem h hh (le_of_eq rfl)
      let ehalf := approx (h / 2) x - F x - c x * (h / 2) ^ 2
      let efull := approx h x - F x - c x * h ^ 2
      have hK : 0 ≤ K := by
        have := hrfull
        have hpow : 0 < h ^ 4 := pow_pos hh 4
        have : 0 ≤ K * h ^ 4 := le_trans (abs_nonneg _) this
        nlinarith
      have hcancel : romberg approx h x - F x = (4 / 3) * ehalf - (1 / 3) * efull := by
        simp [romberg, ehalf, efull]
        ring
      rw [hcancel]
      have ha : |(4 / 3) * ehalf| ≤ (4 / 3) * (K * (h / 2) ^ 4) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)]
        exact mul_le_mul_of_nonneg_left hrhalf (by norm_num)
      have hb : |(1 / 3) * efull| ≤ (1 / 3) * (K * h ^ 4) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        exact mul_le_mul_of_nonneg_left hrfull (by norm_num)
      calc
        |(4 / 3) * ehalf - (1 / 3) * efull| ≤
            |(4 / 3) * ehalf| + |(1 / 3) * efull| := by
              simpa [sub_eq_add_neg] using abs_add_le ((4 / 3) * ehalf) (-((1 / 3) * efull))
        _ ≤ (4 / 3) * (K * (h / 2) ^ 4) + (1 / 3) * (K * h ^ 4) := add_le_add ha hb
        _ = (5 / 12) * K * h ^ 4 := by ring
    · refine ⟨counterF, counterApprox, counterG, ?_, ?_, ?_, ?_⟩
      · intro x
        rfl
      · intro x h hh
        by_cases hsmall : h ^ 2 * x.2.1 ^ 2 ≤ 1
        · simp only [counterApprox, counterF, counterG, if_pos hsmall, sub_zero]
          have hfactor : x.2.1 ^ 2 * h ^ 4 ≤ h ^ 2 := by
            calc
              x.2.1 ^ 2 * h ^ 4 = h ^ 2 * (h ^ 2 * x.2.1 ^ 2) := by ring
              _ ≤ h ^ 2 * 1 := mul_le_mul_of_nonneg_left hsmall (sq_nonneg h)
              _ = h ^ 2 := by ring
          calc
            |x.1 * x.2.1 ^ 2 * h ^ 4| = |x.1| * (x.2.1 ^ 2 * h ^ 4) := by
              rw [abs_mul, abs_mul]
              rw [abs_of_nonneg (sq_nonneg x.2.1), abs_of_nonneg (pow_nonneg (le_of_lt hh) 4)]
              ring_nf
            _ ≤ |x.1| * h ^ 2 := mul_le_mul_of_nonneg_left hfactor (abs_nonneg _)
            _ = h ^ 2 * |x.1| := by ring
        · simp only [counterApprox, counterF, counterG, if_neg hsmall, sub_zero]
          rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hh) 2)]
          exact le_of_eq (by ring)
      · intro x
        let b := x.2.1
        refine ⟨0, x.1 * b ^ 2, 1 / (|b| + 1), ?_, ?_⟩
        · positivity
        · intro h hh hδ
          have hden : 0 < |b| + 1 := by positivity
          have hprod : h * (|b| + 1) < 1 := (lt_div_iff₀ hden).mp hδ
          have hbprod : |b| * h < 1 := by nlinarith [abs_nonneg b]
          have habs : |b * h| < 1 := by
            rw [abs_mul, abs_of_pos hh]
            exact hbprod
          have hsqle : |b * h| ^ 2 ≤ |b * h| := by
            have hp := mul_nonneg (abs_nonneg (b * h)) (sub_nonneg.mpr (le_of_lt habs))
            nlinarith [hp]
          have hsmall : h ^ 2 * b ^ 2 ≤ 1 := by
            calc
              h ^ 2 * b ^ 2 = (b * h) ^ 2 := by ring
              _ = |b * h| ^ 2 := (sq_abs (b * h)).symm
              _ ≤ |b * h| := hsqle
              _ ≤ 1 := le_of_lt habs
          rw [counterApprox, if_pos hsmall, counterF]
          dsimp [b]
          ring
      · intro hex
        rcases hex with ⟨K, δ, hδ, hbound⟩
        let b : ℝ := |K| + 2
        let h : ℝ := min (δ / 2) (1 / (2 * b))
        let x : ℝ × ℝ × ℝ := (1, b, 0)
        have hbpos : 0 < b := by dsimp [b]; positivity
        have hhpos : 0 < h := by
          dsimp [h]
          exact lt_min (by linarith) (one_div_pos.mpr (by positivity))
        have hhδ : h < δ := by
          dsimp [h]
          have hle : min (δ / 2) (1 / (2 * b)) ≤ δ / 2 := min_le_left _ _
          linarith
        have hleRecip : h ≤ 1 / (2 * b) := by dsimp [h]; exact min_le_right _ _
        have hmul : h * b ≤ 1 / 2 := by
          calc
            h * b ≤ (1 / (2 * b)) * b := mul_le_mul_of_nonneg_right hleRecip hbpos.le
            _ = 1 / 2 := by field_simp
        have hprodSq : (h * b) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          have hp := mul_nonneg (sub_nonneg.mpr hmul) (by positivity : (0 : ℝ) ≤ 1 / 2 + h * b)
          nlinarith [hp]
        have hsmall : h ^ 2 * b ^ 2 ≤ 1 := by
          calc
            h ^ 2 * b ^ 2 = (h * b) ^ 2 := by ring
            _ ≤ (1 / 2 : ℝ) ^ 2 := hprodSq
            _ ≤ 1 := by norm_num
        have hhalfsmall : (h / 2) ^ 2 * b ^ 2 ≤ 1 := by
          rw [show (h / 2) ^ 2 * b ^ 2 = (h ^ 2 * b ^ 2) / 4 by ring]
          nlinarith [hsmall]
        have hexact : romberg counterApprox h x = -(b ^ 2 * h ^ 4) / 4 := by
          simp [romberg, counterApprox, hsmall, hhalfsmall, x]
          ring
        have hbnd := hbound x h hhpos hhδ
        rw [hexact] at hbnd
        have hfactor : 0 ≤ b ^ 2 * h ^ 4 := mul_nonneg (sq_nonneg b) (pow_nonneg hhpos.le 4)
        have hterm : -(b ^ 2 * h ^ 4) / 4 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hfactor) (by norm_num)
        have hineq : (b ^ 2 * h ^ 4) / 4 ≤ K * h ^ 4 := by
          simp [counterF, counterG, x, abs_of_nonpos hterm] at hbnd
          nlinarith [hbnd]
        have hh4 : 0 < h ^ 4 := pow_pos hhpos 4
        have hbig : 4 * K < b ^ 2 := by
          dsimp [b]
          nlinarith [abs_nonneg K, sq_nonneg (|K|), le_abs_self K]
        have hbigMul := mul_lt_mul_of_pos_right hbig hh4
        have hineq4 : b ^ 2 * h ^ 4 ≤ (4 * K) * h ^ 4 := by
          calc
            b ^ 2 * h ^ 4 = 4 * ((b ^ 2 * h ^ 4) / 4) := by ring
            _ ≤ 4 * (K * h ^ 4) := mul_le_mul_of_nonneg_left hineq (by norm_num)
            _ = (4 * K) * h ^ 4 := by ring
        linarith
