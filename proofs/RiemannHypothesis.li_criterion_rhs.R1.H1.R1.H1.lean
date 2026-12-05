import OMAReductions.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1
import Mathlib

/-!
# Functional-Equation Reflection for Li's Criterion Right Half-Strip Reduction

Unconditionally proves `OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1.H1` by reflecting any
nontrivial zero `ρ` with `0 < ρ.re < 1 / 2` and `0 < ρ.im` to `s = 1 - conj ρ` via
`riemannZeta_conj` and `riemannZeta_one_sub`.
-/

theorem OMA.solution : OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1.H1 := by
  intro hzf ρ hρ
  obtain ⟨hre0, hre1, him0, hzeta⟩ := hρ
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · exfalso
    set z : ℂ := (starRingEnd ℂ) ρ
    set s : ℂ := 1 - z
    have hz_re : z.re = ρ.re := Complex.conj_re ρ
    have hz_im : z.im = -ρ.im := Complex.conj_im ρ
    have hs_re : s.re = 1 - ρ.re := by simp [s, hz_re]
    have hs_im : s.im = ρ.im := by simp [s, hz_im]
    have hs_gt : 1 / 2 < s.re := by linarith
    have hs_lt : s.re < 1 := by linarith
    have hs_im0 : 0 < s.im := by linarith
    have hz_not_neg_nat : ∀ n : ℕ, z ≠ -(n : ℂ) := by
      intro n hzn
      have hre := congrArg Complex.re hzn
      simp only [hz_re, Complex.neg_re, Complex.natCast_re] at hre
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hz_ne_one : z ≠ 1 := by
      intro hz1
      have hre := congrArg Complex.re hz1
      simp only [hz_re, Complex.one_re] at hre
      linarith
    have hzeta_z : riemannZeta z = 0 := by
      rw [show z = (starRingEnd ℂ) ρ from rfl, riemannZeta_conj, hzeta, map_zero]
    have hzeta_s : riemannZeta s = 0 := by
      change riemannZeta (1 - z) = 0
      rw [riemannZeta_one_sub hz_not_neg_nat hz_ne_one, hzeta_z, mul_zero]
    exact hzf s hs_gt hs_lt hs_im0 hzeta_s
  · exact heq
  · exfalso
    exact hzf ρ hgt hre1 him0 hzeta
