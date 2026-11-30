-- Adapted from lefttosolve2/open-math-agents#74053 (Apache-2.0); modified.
import OMAStatements.S_mo_313273
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

open OMA.S_mo_313273

theorem OMA.solution : type_of% @OMA.S_mo_313273.main := by
  constructor
  · intro d P e ε he hε
    let M : ℝ := 2 + 4 / ε
    have hM : 2 < M := by
      dsimp [M]
      have : 0 < 4 / ε := by positivity
      linarith
    refine ⟨M + 1, by linarith, ?_⟩
    intro q _
    let z : Fin d → ℤ := fun i => ⌊(q : ℝ) * P i - M * e i⌋
    let D := scaledError P q z
    have hround : ‖D - M • e‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
      intro i
      change |((q : ℝ) * P i - (z i : ℝ)) - M * e i| ≤ 1
      have hl := Int.floor_le ((q : ℝ) * P i - M * e i)
      have hu := Int.lt_floor_add_one ((q : ℝ) * P i - M * e i)
      change (z i : ℝ) ≤ (q : ℝ) * P i - M * e i at hl
      change (q : ℝ) * P i - M * e i < (z i : ℝ) + 1 at hu
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hn : ‖M • e‖ = M := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ M), he, mul_one]
    have hnorm : |‖D‖ - M| ≤ 1 := by
      rw [← hn]
      exact (abs_norm_sub_norm_le D (M • e)).trans hround
    obtain ⟨hlo, hhi⟩ := abs_le.mp hnorm
    have hD : 0 < ‖D‖ := by linarith
    have hεD : 2 < ε * ‖D‖ := by
      have hprod := mul_le_mul_of_nonneg_left (show M - 1 ≤ ‖D‖ by linarith) hε.le
      have hid : ε * M = 2 * ε + 4 := by dsimp [M]; field_simp
      nlinarith
    refine ⟨z, ⟨hD, ?_⟩, by linarith⟩
    change ‖‖D‖⁻¹ • D - e‖ < ε
    have hscale : ‖‖D‖⁻¹ • D - e‖ * ‖D‖ = ‖‖D‖ • (‖D‖⁻¹ • D - e)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hD.le, mul_comm]
    have hdecomp : ‖D‖ • (‖D‖⁻¹ • D - e) = (D - M • e) + (M - ‖D‖) • e := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hD.ne', one_smul, sub_smul]
      abel
    have htail : ‖(M - ‖D‖) • e‖ ≤ 1 := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_sub_comm]
      exact hnorm
    have hbound : ‖‖D‖⁻¹ • D - e‖ * ‖D‖ ≤ 2 := by
      rw [hscale, hdecomp]
      exact (norm_add_le _ _).trans (by linarith)
    by_contra! hcontra
    linarith [mul_le_mul_of_nonneg_right hcontra hD.le]
  · let P : Fin 2 → ℝ := fun _ => Real.sqrt 2
    let e : Fin 2 → ℝ := ![1, -1]
    have he : ‖e‖ = 1 := by
      apply le_antisymm
      · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
        intro i
        fin_cases i <;> norm_num [e]
      · simpa [e] using norm_le_pi_norm e 0
    refine ⟨P, e, irrational_sqrt_two, irrational_sqrt_two, he, ?_⟩
    intro a C ha hC
    let R : ℝ := (2 * C) ^ (a - 1)⁻¹
    have hR0 : 0 ≤ R := Real.rpow_nonneg (by positivity) _
    have hR : R ^ (a - 1) = 2 * C := by
      dsimp [R]
      rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * C),
        inv_mul_cancel₀ (sub_pos.mpr ha).ne', Real.rpow_one]
    refine ⟨⌈R⌉₊ + 1, ?_⟩
    intro q z hq hd
    let D := scaledError P q z
    change 0 < ‖D‖ ∧ ‖‖D‖⁻¹ • D - e‖ < 1/2 at hd
    have hz : z 0 ≠ z 1 := by
      intro hz
      have h0 := (norm_le_pi_norm (‖D‖⁻¹ • D - e) 0).trans_lt hd.2
      have h1 := (norm_le_pi_norm (‖D‖⁻¹ • D - e) 1).trans_lt hd.2
      change |‖D‖⁻¹ * ((q : ℝ) * Real.sqrt 2 - (z 0 : ℝ)) - 1| < 1/2 at h0
      change |‖D‖⁻¹ * ((q : ℝ) * Real.sqrt 2 - (z 1 : ℝ)) - (-1)| < 1/2 at h1
      rw [hz] at h0
      linarith [(abs_lt.mp h0).1, (abs_lt.mp h1).2]
    have hgap : (1 : ℝ) ≤ |(z 1 : ℝ) - (z 0 : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hz.symm)
    have hdist : |(z 1 : ℝ) - (z 0 : ℝ)| = |D 0 - D 1| := by
      congr 1
      change (z 1 : ℝ) - (z 0 : ℝ) =
        ((q : ℝ) * Real.sqrt 2 - (z 0 : ℝ)) -
        ((q : ℝ) * Real.sqrt 2 - (z 1 : ℝ))
      ring
    have hsum := norm_sub_le (D 0) (D 1)
    rw [Real.norm_eq_abs, ← hdist] at hsum
    have hD : (1/2 : ℝ) ≤ ‖D‖ := by
      linarith [norm_le_pi_norm D 0, norm_le_pi_norm D 1]
    have hqR : R < (q : ℝ) := (Nat.le_ceil R).trans_lt
      (by exact_mod_cast Nat.lt_of_succ_le hq)
    have hpow : 2 * C < (q : ℝ) ^ (a - 1) := by
      rw [← hR]
      exact Real.rpow_lt_rpow hR0 hqR (sub_pos.mpr ha)
    change C < (q : ℝ) ^ (a - 1) * ‖D‖
    have hmul := mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg (Nat.cast_nonneg q) (a - 1))
    linarith

