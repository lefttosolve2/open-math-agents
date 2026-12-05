import OMAStatements.S_arxiv_2507_22381
import Mathlib

open scoped Interval
open OMA

 theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22381.main := by
  intro n ω hω
  dsimp
  by_cases hn : n = 0
  · subst n
    simp
  · have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_ne_zero hn
    let a : ℝ := Real.sqrt (2 * (n : ℝ) / ω)
    let C : ℝ := 2 * (n : ℝ) * ω
    have ha : 0 < a := by
      dsimp [a]
      positivity
    have ha2 : a ^ 2 = 2 * (n : ℝ) / ω := by
      dsimp [a]
      rw [Real.sq_sqrt]
      positivity
    have hC : 0 < C := by dsimp [C]; positivity
    let g : ℝ → ℝ := fun t => Real.sqrt (C * (1 - (t / a) ^ 2))
    have hg : Continuous g := by
      dsimp [g]
      fun_prop
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ => a * t) a x := by
      intro x hx
      simpa using (hasDerivAt_id x).const_mul a
    have hcomp := intervalIntegral.integral_comp_mul_deriv hderiv
      (by fun_prop) hg
    have hcomp' : (∫ t in (-1 : ℝ)..1, g (a * t) * a) = ∫ z in (-a)..a, g z := by
      simpa [Function.comp_def] using hcomp
    have hscale : (∫ z in (-a)..a, Real.sqrt (C * (1 - (z / a) ^ 2))) =
        a * (Real.sqrt C * (Real.pi / 2)) := by
      have hleft := hcomp'
      have hpoint : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
          g (a * t) * a = a * (Real.sqrt C * Real.sqrt (1 - t ^ 2)) := by
        intro t ht
        have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := by simpa [Set.uIcc_of_le] using ht
        dsimp [g]
        rw [show (a * t / a) ^ 2 = t ^ 2 by field_simp]
        rw [Real.sqrt_mul (le_of_lt hC)]
        ring
      have hi : (∫ t in (-1 : ℝ)..1, g (a * t) * a) =
          ∫ t in (-1 : ℝ)..1, a * (Real.sqrt C * Real.sqrt (1 - t ^ 2)) := by
        apply intervalIntegral.integral_congr
        exact hpoint
      rw [hi] at hleft

      rw [intervalIntegral.integral_const_mul] at hleft
      rw [intervalIntegral.integral_const_mul] at hleft
      rw [integral_sqrt_one_sub_sq] at hleft
      have heq : (∫ z in (-a)..a, g z) =
          (∫ z in (-a)..a, Real.sqrt (C * (1 - (z / a) ^ 2))) := by rfl
      rw [heq] at hleft
      rw [hleft.symm]
    have hintegrand : (∫ z in (-a)..a, Real.sqrt (C - ω ^ 2 * z ^ 2)) =
        ∫ z in (-a)..a, Real.sqrt (C * (1 - (z / a) ^ 2)) := by
      apply intervalIntegral.integral_congr
      intro z hz
      have hu : Set.uIcc (-a) a = Set.Icc (-a) a := Set.uIcc_of_le (by linarith)
      have hz' : z ∈ Set.Icc (-a) a := by
        rw [← hu]
        exact hz
      have hza1 : -1 ≤ z / a := by
        apply (le_div_iff₀ ha).2
        nlinarith [hz'.1]
      have hza2 : z / a ≤ 1 := by
        apply (div_le_iff₀ ha).2
        nlinarith [hz'.2]
      apply congrArg Real.sqrt
      dsimp [C]
      field_simp [ne_of_gt ha]
      rw [ha2]
      field_simp [hω.ne']
    rw [show 2 * (n : ℝ) * ω = C by rfl]
    rw [hintegrand, hscale]
    dsimp [C, a]
    have hs1 : Real.sqrt (2 * (n : ℝ) / ω) * Real.sqrt (2 * (n : ℝ) * ω) = 2 * (n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ (2 * (n : ℝ) / ω))]
      field_simp
      have h1 : 0 ≤ 2 * (n : ℝ) / ω := by positivity
      have h2 : 0 ≤ 2 * (n : ℝ) * ω := by positivity
      have hprod : (2 * (n : ℝ) / ω) * (2 * (n : ℝ) * ω) = (2 * (n : ℝ)) ^ 2 := by
        field_simp
      have he : (2 ^ 2 * (n : ℝ) ^ 2) = (2 * (n : ℝ)) ^ 2 := by ring
      rw [he, Real.sqrt_sq_eq_abs, abs_of_nonneg]
      positivity
    calc
      a * (Real.sqrt C * (Real.pi / 2)) = (a * Real.sqrt C) * (Real.pi / 2) := by ring
      _ = (2 * (n : ℝ)) * (Real.pi / 2) := by rw [hs1]
      _ = (n : ℝ) * Real.pi := by ring
