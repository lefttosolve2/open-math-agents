import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For q > 0 the real power (q ^ 2) ^ ((s - 1) / 2) equals q ^ (s - 1), and every sample point
1 + i / (k + 1) is fixed by s ↦ 2 - conj s, so the reflection symmetry forces a zero real part.
-/

namespace WeakBSDConductorBridge

theorem powl (q : ℕ) (hq : q ≠ 0) (s : ℂ) :
    (((q : ℝ) ^ 2 : ℝ) : ℂ) ^ ((s - 1) / 2) = (q : ℂ) ^ (s - 1) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have e1 : Complex.log (((q : ℝ) ^ 2 : ℝ) : ℂ) = 2 * Complex.log ((q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hq0.le, Real.log_pow]
    push_cast
    ring
  have h1 : (((q : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : ((q : ℝ) ^ 2) ≠ 0)
  have h2 : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2, e1]
  congr 1
  push_cast
  ring

theorem fixedPt (k : ℕ) :
    2 - starRingEnd ℂ (1 + (1 / ((k : ℂ) + 1)) * Complex.I) =
      1 + (1 / ((k : ℂ) + 1)) * Complex.I := by
  simp only [map_add, map_mul, map_div₀, map_one, Complex.conj_I, Complex.conj_natCast]
  ring

theorem re_zero (F : ℂ → ℂ) (h : ∀ s : ℂ, F (2 - starRingEnd ℂ s) = -starRingEnd ℂ (F s))
    (k : ℕ) : (F (1 + (1 / ((k : ℂ) + 1)) * Complex.I)).re = 0 := by
  have h1 := h (1 + (1 / ((k : ℂ) + 1)) * Complex.I)
  rw [fixedPt] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.neg_re, Complex.conj_re] at h2
  linarith

end WeakBSDConductorBridge

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h E _
  obtain ⟨N, hN, hq⟩ := h E
  refine ⟨N, hN, fun q _ hNq χ => ?_⟩
  obtain ⟨F, hF, hs, hrefl⟩ := hq q hNq χ
  refine ⟨F, hF, fun s hsre => ?_, WeakBSDConductorBridge.re_zero F hrefl⟩
  rw [hs s hsre, WeakBSDConductorBridge.powl q (NeZero.ne q)]
