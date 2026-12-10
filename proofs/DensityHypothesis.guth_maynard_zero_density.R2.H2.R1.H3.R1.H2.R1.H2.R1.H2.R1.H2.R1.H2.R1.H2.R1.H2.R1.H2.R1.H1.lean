import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Dyadic Log-Frequency Separation & Parabolic Cosine Decay

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.
-/

open Finset MeasureTheory

private lemma log_ratio_lower_of_lt {N m n : ℕ} (hN : 1 ≤ N)
    (hm : m ∈ Finset.Ioc N (2 * N)) (hn : n ∈ Finset.Ioc N (2 * N)) (hmn : m < n) :
    (1 : ℝ) / (2 * (N : ℝ)) ≤ Real.log ((n : ℝ) / (m : ℝ)) := by
  simp only [Finset.mem_Ioc] at hm hn
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmPos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := lt_of_le_of_lt (Nat.zero_le N) hm.1
    exact_mod_cast this
  have hnPos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le N) hn.1
    exact_mod_cast this
  let y : ℝ := (n : ℝ) / (m : ℝ)
  have hyPos : 0 < y := div_pos hnPos hmPos
  have hLogLower : 1 - y⁻¹ ≤ Real.log y := by
    have hExp := Real.add_one_le_exp (-Real.log y)
    rw [Real.exp_neg, Real.exp_log hyPos] at hExp
    linarith
  have hyInv : y⁻¹ = (m : ℝ) / (n : ℝ) := inv_div (n : ℝ) (m : ℝ)
  have hDiffGe1 : (1 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
    have hNat : m + 1 ≤ n := hmn
    have hCast : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hNat
    linarith
  have hnLe2N : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn.2
  have hFrac : (1 : ℝ) / (2 * (N : ℝ)) ≤ 1 - y⁻¹ := by
    rw [hyInv, one_sub_div hnPos.ne']
    calc
      (1 : ℝ) / (2 * (N : ℝ)) ≤ ((n : ℝ) - (m : ℝ)) / (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right hDiffGe1 (by positivity)
      _ ≤ ((n : ℝ) - (m : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) hnPos hnLe2N
  exact hFrac.trans hLogLower

private lemma parabolic_cosine_decay_aux (R Ω : ℝ) (hR : 0 < R) (hΩ : Ω ≠ 0) :
    |∫ u in (-R)..R, (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) * Real.cos (Ω * u)| ≤
      4 / (Ω ^ (2 : ℕ) * R) + 4 / (|Ω| ^ (3 : ℕ) * R ^ (2 : ℕ)) := by
  have hRNe : R ≠ 0 := hR.ne'
  let P : ℝ → ℝ := fun u =>
    (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) * (Real.sin (Ω * u) / Ω) -
      (2 * u * Real.cos (Ω * u)) / (Ω ^ (2 : ℕ) * R ^ (2 : ℕ)) +
      (2 * Real.sin (Ω * u)) / (Ω ^ (3 : ℕ) * R ^ (2 : ℕ))
  let f : ℝ → ℝ := fun u => (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) * Real.cos (Ω * u)
  have hDeriv : ∀ u : ℝ, HasDerivAt P (f u) u := by
    intro u
    have hLin : HasDerivAt (fun x : ℝ => Ω * x) Ω u := by
      have h := (hasDerivAt_id' u).const_mul Ω
      have hEq : Ω * 1 = Ω := mul_one Ω
      rwa [hEq] at h
    have hSin : HasDerivAt (fun x : ℝ => Real.sin (Ω * x)) (Real.cos (Ω * u) * Ω) u :=
      (Real.hasDerivAt_sin (Ω * u)).comp u hLin
    have hCos : HasDerivAt (fun x : ℝ => Real.cos (Ω * x)) (-Real.sin (Ω * u) * Ω) u :=
      (Real.hasDerivAt_cos (Ω * u)).comp u hLin
    have hSq : HasDerivAt (fun x : ℝ => x ^ (2 : ℕ)) (2 * u) u := by
      have hFn : (fun x : ℝ => x ^ (2 : ℕ)) = (fun x : ℝ => x * x) := by ext x; ring
      rw [hFn]
      have h := (hasDerivAt_id' u).mul (hasDerivAt_id' u)
      have hEq : 1 * u + u * 1 = 2 * u := by ring
      rwa [hEq] at h
    have hPara : HasDerivAt (fun x : ℝ => 1 - x ^ (2 : ℕ) / R ^ (2 : ℕ))
        (-(2 * u / R ^ (2 : ℕ))) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).sub (hSq.div_const (R ^ (2 : ℕ)))
      have hEq : 0 - 2 * u / R ^ (2 : ℕ) = -(2 * u / R ^ (2 : ℕ)) := by ring
      rwa [hEq] at h
    have hTerm1 := hPara.mul (hSin.div_const Ω)
    have hU2 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
      have h := (hasDerivAt_id' u).const_mul 2
      have hEq : (2 : ℝ) * 1 = 2 := by ring
      rwa [hEq] at h
    have hTerm2 := (hU2.mul hCos).div_const (Ω ^ (2 : ℕ) * R ^ (2 : ℕ))
    have hTerm3 := (hSin.const_mul 2).div_const (Ω ^ (3 : ℕ) * R ^ (2 : ℕ))
    have hTot := (hTerm1.sub hTerm2).add hTerm3
    have hSimp :
        -(2 * u / R ^ (2 : ℕ)) * (Real.sin (Ω * u) / Ω) +
            (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) * (Real.cos (Ω * u) * Ω / Ω) -
          (2 * Real.cos (Ω * u) + 2 * u * (-Real.sin (Ω * u) * Ω)) /
            (Ω ^ (2 : ℕ) * R ^ (2 : ℕ)) +
          2 * (Real.cos (Ω * u) * Ω) / (Ω ^ (3 : ℕ) * R ^ (2 : ℕ)) = f u := by
      dsimp [f]
      field_simp [hΩ, hRNe]
      ring
    rwa [hSimp] at hTot
  have hfCont : Continuous f := by
    dsimp [f]
    exact (continuous_const.sub ((continuous_pow 2).div_const _)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hFTC : (∫ u in (-R)..R, f u) = P R - P (-R) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDeriv x)
      (hfCont.intervalIntegrable _ _)
  rw [hFTC]
  have hPR : P R - P (-R) =
      -(4 * Real.cos (Ω * R)) / (Ω ^ (2 : ℕ) * R) +
        (4 * Real.sin (Ω * R)) / (Ω ^ (3 : ℕ) * R ^ (2 : ℕ)) := by
    dsimp [P]
    have hCosEven : Real.cos (Ω * (-R)) = Real.cos (Ω * R) := by
      rw [mul_neg, Real.cos_neg]
    have hSinOdd : Real.sin (Ω * (-R)) = -Real.sin (Ω * R) := by
      rw [mul_neg, Real.sin_neg]
    rw [hCosEven, hSinOdd]
    field_simp [hΩ, hRNe]
    ring
  rw [hPR]
  have hAbs1 :
      |-(4 * Real.cos (Ω * R)) / (Ω ^ (2 : ℕ) * R)| ≤ 4 / (Ω ^ (2 : ℕ) * R) := by
    have hDenPos : 0 < Ω ^ (2 : ℕ) * R := mul_pos (sq_pos_of_ne_zero hΩ) hR
    rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hDenPos]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)) hDenPos.le
  have hAbs2 :
      |(4 * Real.sin (Ω * R)) / (Ω ^ (3 : ℕ) * R ^ (2 : ℕ))| ≤
        4 / (|Ω| ^ (3 : ℕ) * R ^ (2 : ℕ)) := by
    have hDenAbs : |Ω ^ (3 : ℕ) * R ^ (2 : ℕ)| = |Ω| ^ (3 : ℕ) * R ^ (2 : ℕ) := by
      rw [abs_mul, abs_pow, abs_of_pos (sq_pos_of_pos hR)]
    have hDenPos : 0 < |Ω| ^ (3 : ℕ) * R ^ (2 : ℕ) :=
      mul_pos (pow_pos (abs_pos.mpr hΩ) 3) (sq_pos_of_pos hR)
    rw [abs_div, hDenAbs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)) hDenPos.le
  exact (abs_add_le _ _).trans (add_le_add hAbs1 hAbs2)

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, parabolic_cosine_decay_aux⟩
  intro N n m hN hn hm hnm
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have h := log_ratio_lower_of_lt hN hm hn hlt
    exact h.trans (le_abs_self _)
  · exact absurd rfl hnm
  · have h := log_ratio_lower_of_lt hN hn hm hgt
    have hmPos : (0 : ℝ) < (m : ℝ) := by
      have : 0 < m := lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp hm).1
      exact_mod_cast this
    have hnPos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp hn).1
      exact_mod_cast this
    have hSkew : Real.log ((n : ℝ) / (m : ℝ)) = -Real.log ((m : ℝ) / (n : ℝ)) := by
      rw [Real.log_div hnPos.ne' hmPos.ne', Real.log_div hmPos.ne' hnPos.ne']
      ring
    rw [hSkew, abs_neg]
    exact h.trans (le_abs_self _)
