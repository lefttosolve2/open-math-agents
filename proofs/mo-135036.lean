import OMAStatements.S_mo_135036
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_135036.main := by
  intro u f c
  have hpi : Real.pi < 4 := Real.pi_lt_four
  refine ⟨fun x t ht0 ht3 => ?_, ?_, fun t _ _ => ?_, ?_⟩
  · have hd1 : ∀ y, HasDerivAt (fun y => u (y, t)) ((1 - t) * (1 / (1 + y ^ 2))) y := by
      intro y
      have := ((Real.hasDerivAt_arctan y).const_mul (1 - t)).const_add 10
      exact this
    have hfun : deriv (fun y => u (y, t)) = fun y => (1 - t) * (1 + y ^ 2)⁻¹ := by
      funext y; rw [(hd1 y).deriv, one_div]
    have hq : (1 + x ^ 2) ≠ 0 := by positivity
    have hd2 : HasDerivAt (fun y => (1 - t) * (1 + y ^ 2)⁻¹)
        ((1 - t) * (-(2 * x) / (1 + x ^ 2) ^ 2)) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).const_add 1)
      have := (h1.inv hq).const_mul (1 - t)
      exact this.congr_deriv (by ring)
    have hd3 : HasDerivAt (fun s => u (x, s)) (-Real.arctan x) t := by
      have h1 : HasDerivAt (fun s : ℝ => 10 + (1 - s) * Real.arctan x) ((0 - 1) * Real.arctan x) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (Real.arctan x)).const_add 10
      exact h1.congr_deriv (by ring)
    rw [hfun, hd2.deriv, hd3.deriv]
    have hb := Real.arctan_lt_pi_div_two x
    have hb' := Real.neg_pi_div_two_lt_arctan x
    have hu : (10 + (1 - t) * Real.arctan x) ≠ 0 := by
      have : -2 < 1 - t := by linarith
      have : 1 - t < 1 := by linarith
      nlinarith [abs_lt.2 ⟨hb', hb⟩]
    show (1 - t) * (-(2 * x) / (1 + x ^ 2) ^ 2) +
        (-2 * Real.arctan x + 2 * x * (1 - t) / (1 + x ^ 2) ^ 2) / (10 + (1 - t) * Real.arctan x) *
          (10 + (1 - t) * Real.arctan x) - -Real.arctan x = -Real.arctan x
    rw [div_mul_cancel₀ _ hu]
    field_simp
    ring
  · intro a b hab
    show 10 + (1 - 0) * Real.arctan a ≤ 10 + (1 - 0) * Real.arctan b
    have := Real.arctan_strictMono.monotone hab
    linarith
  · intro a b hab
    show -Real.arctan b ≤ -Real.arctan a
    have := Real.arctan_strictMono.monotone hab
    linarith
  · intro hm
    have h := hm (show (0 : ℝ) ≤ 1 by norm_num)
    change 10 + (1 - 2) * Real.arctan 0 ≤ 10 + (1 - 2) * Real.arctan 1 at h
    rw [Real.arctan_zero, Real.arctan_one] at h
    have := Real.pi_pos
    linarith
