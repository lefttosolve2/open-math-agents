import OMAStatements.S_mo_250894
import Mathlib

namespace P250894
open MeasureTheory

theorem scale (C : ℝ) (hC : 0 < C) (u0 : ℝ → ℝ) (hu0c : ContDiff ℝ (↑(⊤ : ℕ∞)) u0)
    (hu0s : HasCompactSupport u0) (A B : ℝ) (hA : A = ∫ x, u0 x ^ 2)
    (hB : B = ∫ x, deriv u0 x ^ 2) (ε : ℝ) (hεpos : 0 < ε)
    (hu : ∀ u : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) u → HasCompactSupport u →
      (∫ x, u x ^ 2) + (∫ x, deriv u x ^ 2) ≤ C * (∫ x, deriv u x ^ 2)) :
    ε⁻¹ * A + ε * B ≤ C * (ε * B) := by
  let u : ℝ → ℝ := fun x => u0 (ε * x)
  have huc : ContDiff ℝ (↑(⊤ : ℕ∞)) u := hu0c.comp (contDiff_const.mul contDiff_id)
  have hus : HasCompactSupport u := by
    have h := hu0s.comp_smul (α := ℝ) (c := ε) hεpos.ne'
    simp only [smul_eq_mul] at h
    exact h
  have hint1 : ∫ x, u x ^ 2 = ε⁻¹ * A := by
    have := MeasureTheory.Measure.integral_comp_mul_left (fun y => u0 y ^ 2) ε
    rw [hA]
    rw [this, abs_of_pos (inv_pos.2 hεpos), smul_eq_mul]
  have hderiv : ∀ x, deriv u x = ε * deriv u0 (ε * x) := fun x => by
    rw [show u = fun x => u0 (ε * x) from rfl, deriv_comp_mul_left, smul_eq_mul]
  have hint2 : ∫ x, deriv u x ^ 2 = ε * B := by
    simp_rw [hderiv, mul_pow]
    rw [integral_const_mul,
      MeasureTheory.Measure.integral_comp_mul_left (fun y => deriv u0 y ^ 2) ε,
      abs_of_pos (inv_pos.2 hεpos), smul_eq_mul, pow_two, mul_assoc,
      mul_inv_cancel_left₀ hεpos.ne', hB]
  have key := hu u huc hus
  rw [hint1, hint2] at key
  exact key

theorem final (A B C ε : ℝ) (hApos : 0 < A) (hBnn : 0 ≤ B) (hC : 0 < C) (hεpos : 0 < ε)
    (hε1 : ε ≤ 1) (hε2 : ε ≤ A / (2 * (C * B + 1)))
    (key : ε⁻¹ * A + ε * B ≤ C * (ε * B)) : False := by
  have hK : 0 ≤ C * B := mul_nonneg hC.le hBnn
  have h3 : A ≤ C * B * ε ^ 2 := by
    have := mul_le_mul_of_nonneg_left key hεpos.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hεpos.ne', one_mul] at this
    nlinarith [mul_nonneg (mul_nonneg hεpos.le hεpos.le) hBnn]
  have h4 : ε ^ 2 ≤ ε := by nlinarith
  have h5 : C * B * ε ≤ C * B * (A / (2 * (C * B + 1))) := mul_le_mul_of_nonneg_left hε2 hK
  have h6 : C * B * (A / (2 * (C * B + 1))) < A := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h4 hK]

end P250894

open MeasureTheory P250894 in
theorem OMA.solution : type_of% @OMA.S_mo_250894.main := by
  rintro ⟨C, hC, hu⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hu0c : ContDiff ℝ (↑(⊤ : ℕ∞)) (b : ℝ → ℝ) := b.contDiff
  have hu0s : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  have hApos : 0 < ∫ x, (b : ℝ → ℝ) x ^ 2 := by
    have h1 : (b : ℝ → ℝ) 0 = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_self]; exact b.rIn_pos.le)
    have hs : HasCompactSupport ((fun y : ℝ => y ^ 2) ∘ (b : ℝ → ℝ)) :=
      hu0s.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
    have hne : (fun y : ℝ => y ^ 2) ((b : ℝ → ℝ) 0) ≠ 0 := by
      rw [h1]; norm_num
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (b.continuous.pow 2) hs (fun x => sq_nonneg _) hne
  have hBnn : 0 ≤ ∫ x, deriv (b : ℝ → ℝ) x ^ 2 := integral_nonneg fun x => sq_nonneg _
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ x, (b : ℝ → ℝ) x ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ x, deriv (b : ℝ → ℝ) x ^ 2 := ⟨_, rfl⟩
  rw [← hA] at hApos
  rw [← hB] at hBnn
  have hden : 0 < 2 * (C * B + 1) := by
    have := mul_nonneg hC.le hBnn
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (A / (2 * (C * B + 1))) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by
    rw [hε]; exact lt_min one_pos (div_pos hApos hden)
  have hε1 : ε ≤ 1 := by rw [hε]; exact min_le_left _ _
  have hε2 : ε ≤ A / (2 * (C * B + 1)) := by rw [hε]; exact min_le_right _ _
  exact final A B C ε hApos hBnn hC hεpos hε1 hε2
    (scale C hC _ hu0c hu0s A B hA hB ε hεpos hu)
