import OMAStatements.S_mo_153004
import Mathlib

/-!
The derivative is the chain rule for the two logarithms. For the integral, by Tonelli the inner
integral over `s` at height `h > 0` is at least `∫_{-h}^{h} 1/(2πh) ds = 1/π`, and integrating
`1/π` over `h ∈ (0, ∞)` gives `∞`.
-/

open MeasureTheory Set OMA.S_mo_153004
open scoped ENNReal

private lemma part1 (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (green x y) (y / (Real.pi * (x^2 + y^2))) 0 := by
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + (y + t) ^ 2) (2 * y) 0 :=
    (((hasDerivAt_id (0:ℝ)).const_add y).pow 2 |>.const_add (x ^ 2)).congr_deriv (by simp)
  have h2 : HasDerivAt (fun t : ℝ => x ^ 2 + (y - t) ^ 2) (-(2 * y)) 0 :=
    (((hasDerivAt_id (0:ℝ)).const_sub y).pow 2 |>.const_add (x ^ 2)).congr_deriv (by simp)
  have hl1 := h1.log (by simp only [add_zero]; positivity)
  have hl2 := h2.log (by simp only [sub_zero]; positivity)
  have := (hl1.sub hl2).div_const (4 * Real.pi)
  unfold green
  refine this.congr_deriv ?_
  simp only [add_zero, sub_zero]
  field_simp
  ring

private lemma inner_ge (h : ℝ) (hh : 0 < h) :
    ENNReal.ofReal (1 / Real.pi) ≤ ∫⁻ s : ℝ, ENNReal.ofReal (h / (Real.pi * (s ^ 2 + h ^ 2))) := by
  calc ENNReal.ofReal (1 / Real.pi)
      = ENNReal.ofReal (1 / (2 * Real.pi * h)) * volume (Icc (-h) h) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring
    _ = ∫⁻ s in Icc (-h) h, ENNReal.ofReal (1 / (2 * Real.pi * h)) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ s in Icc (-h) h, ENNReal.ofReal (h / (Real.pi * (s ^ 2 + h ^ 2))) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro s hs
        apply ENNReal.ofReal_le_ofReal
        have hs2 : s ^ 2 ≤ h ^ 2 := by
          have := abs_le.2 ⟨hs.1, hs.2⟩
          nlinarith [abs_nonneg s, sq_abs s]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_pos]
    _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal (h / (Real.pi * (s ^ 2 + h ^ 2))) := setLIntegral_le_lintegral _ _

private lemma part2 : (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (p.1 / (Real.pi * (p.2^2 + p.1^2)))) = ∞ := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ (by fun_prop)]
  apply eq_top_iff.2
  calc ∞ = ∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (1 / Real.pi) := by
        rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top]
        simp [Real.pi_pos]
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioi fun h hh => inner_ge h hh

theorem OMA.solution : type_of% @OMA.S_mo_153004.main := by
  exact ⟨part1, part2⟩
