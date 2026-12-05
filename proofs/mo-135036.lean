import OMAStatements.S_mo_135036
import Mathlib

/-!
Direct computation: u(x,t) = 10 + (1 - t) arctan x has u_xx = (1 - t)(-2x)/(1 + x^2)^2 and
u_t = -arctan x, and u > 0 for 0 < t < 3 since |(1 - t) arctan x| < 4, so c u cancels the rest.
Monotonicity claims follow from the strict monotonicity of arctan, and arctan 0 < arctan 1
shows that x ↦ 10 - arctan x is not monotone.
-/

theorem OMA.solution : type_of% @OMA.S_mo_135036.main := by
  intro u f c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t ht0 ht3
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hd1 : deriv (fun y => u (y, t)) = fun y => (1 - t) * (1 / (1 + y ^ 2)) := by
      funext y
      show deriv (fun y => 10 + (1 - t) * Real.arctan y) y = _
      exact (((Real.hasDerivAt_arctan y).const_mul (1 - t)).const_add 10).deriv
    have hg : HasDerivAt (fun y => 1 + y ^ 2) (2 * x) x :=
      ((hasDerivAt_pow 2 x).const_add 1).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun y => (1 - t) * (1 / (1 + y ^ 2)))
        ((1 - t) * ((0 * (1 + x ^ 2) - 1 * (2 * x)) / (1 + x ^ 2) ^ 2)) x :=
      ((hasDerivAt_const x (1 : ℝ)).div hg hpos.ne').const_mul (1 - t)
    have h3 : HasDerivAt (fun s => u (x, s)) (-Real.arctan x) t := by
      show HasDerivAt (fun s => 10 + (1 - s) * Real.arctan x) (-Real.arctan x) t
      exact ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' (x := t))).mul_const
        (Real.arctan x)).const_add 10).congr_deriv (by ring)
    have a1 : Real.arctan x < 2 := by
      linarith [Real.arctan_lt_pi_div_two x, Real.pi_lt_four]
    have a2 : -2 < Real.arctan x := by
      linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_lt_four]
    have hu : 10 + (1 - t) * Real.arctan x ≠ 0 := by
      have p1 := mul_pos (show 0 < 2 - Real.arctan x by linarith) (show 0 < 2 - (1 - t) by linarith)
      have p2 := mul_pos (show 0 < Real.arctan x + 2 by linarith) (show 0 < (1 - t) + 2 by linarith)
      nlinarith
    rw [hd1, h2.deriv, h3.deriv]
    simp only [c, u, f]
    rw [div_mul_cancel₀ _ hu]
    field_simp
    ring
  · intro a b hab
    show 10 + (1 - 0) * Real.arctan a ≤ 10 + (1 - 0) * Real.arctan b
    linarith [Real.arctan_strictMono.monotone hab]
  · intro t _ _ a b hab
    show -Real.arctan b ≤ -Real.arctan a
    linarith [Real.arctan_strictMono.monotone hab]
  · intro hm
    have h := hm (show (0 : ℝ) ≤ 1 by norm_num)
    change 10 + (1 - 2) * Real.arctan 0 ≤ 10 + (1 - 2) * Real.arctan 1 at h
    rw [Real.arctan_zero, Real.arctan_one] at h
    linarith [Real.pi_pos]
