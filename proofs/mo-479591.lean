import OMAStatements.S_mo_479591
import Mathlib

namespace OMA.P_mo_479591


theorem hd (a s : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.cos (a * s), Real.sin (a * s)))
      (-Real.sin (a * s) * a, Real.cos (a * s) * a) s := by
  have h1 : HasDerivAt (fun s : ℝ => a * s) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  exact (h1.cos).prodMk (h1.sin)

theorem integrand (a s : ℝ) :
    (-((fun s : ℝ => (Real.cos (a * s), Real.sin (a * s))) s).2) *
        (deriv (fun s : ℝ => (Real.cos (a * s), Real.sin (a * s))) s).1 +
      ((fun s : ℝ => (Real.cos (a * s), Real.sin (a * s))) s).1 *
        (deriv (fun s : ℝ => (Real.cos (a * s), Real.sin (a * s))) s).2 = a := by
  rw [(hd a s).deriv]
  show -(Real.sin (a * s)) * (-Real.sin (a * s) * a) + Real.cos (a * s) * (Real.cos (a * s) * a) = a
  linear_combination a * Real.sin_sq_add_cos_sq (a * s)

theorem integral_eq (a : ℝ) :
    ∫ s in (0:ℝ)..1,
      ((-((fun s : ℝ => (Real.cos (a * s), Real.sin (a * s))) s).2) *
        (deriv (fun s : ℝ => (Real.cos (a * s), Real.sin (a * s))) s).1 +
      ((fun s : ℝ => (Real.cos (a * s), Real.sin (a * s))) s).1 *
        (deriv (fun s : ℝ => (Real.cos (a * s), Real.sin (a * s))) s).2) = a := by
  rw [intervalIntegral.integral_congr (g := fun _ => a) (fun s _ => integrand a s)]
  simp

theorem smooth (a : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => (Real.cos (a * s), Real.sin (a * s))) := by
  fun_prop

end OMA.P_mo_479591

open OMA.P_mo_479591 in
theorem OMA.solution : type_of% @OMA.S_mo_479591.main := by
  refine ⟨fun s : ℝ => (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)),
    fun s : ℝ => (Real.cos (4 * Real.pi * s), Real.sin (4 * Real.pi * s)),
    smooth _, smooth _, ?_, ?_, ?_, fun p => -p.2, fun p => p.1, ?_, ?_, ?_⟩
  · intro s
    have h : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
    simp only [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro s
    have h : 4 * Real.pi * (s + 1) = 4 * Real.pi * s + 2 * Real.pi + 2 * Real.pi := by ring
    simp only [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · ext p
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨s / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have h : 4 * Real.pi * (s / 2) = 2 * Real.pi * s := by ring
      simp only [h]
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      by_cases hs : s ≤ 1 / 2
      · refine ⟨2 * s, ⟨by linarith, by linarith⟩, ?_⟩
        have h : 2 * Real.pi * (2 * s) = 4 * Real.pi * s := by ring
        simp only [h]
      · have hs := lt_of_not_ge hs
        refine ⟨2 * s - 1, ⟨by linarith, by linarith⟩, ?_⟩
        have h : 2 * Real.pi * (2 * s - 1) = 4 * Real.pi * s - 2 * Real.pi := by ring
        simp only [h, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  · fun_prop
  · fun_prop
  · have h1 := integral_eq (2 * Real.pi)
    have h2 := integral_eq (4 * Real.pi)
    simp only at h1 h2 ⊢
    rw [h1, h2, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    intro h
    linarith [Real.pi_pos]
