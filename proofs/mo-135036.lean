import OMAStatements.S_mo_135036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135036.main := by
  intro u f c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t ht ht3
    -- bounds on arctan and positivity of `u`
    have ha1 : Real.arctan x < 2 := by
      have := Real.arctan_lt_pi_div_two x
      have := Real.pi_lt_four
      linarith
    have ha2 : -2 < Real.arctan x := by
      have := Real.neg_pi_div_two_lt_arctan x
      have := Real.pi_lt_four
      linarith
    have hU : 0 < 10 + (1 - t) * Real.arctan x := by
      nlinarith [mul_pos (sub_pos.mpr ha1) (show (0 : ℝ) < 2 + (1 - t) by linarith),
        mul_pos (show (0 : ℝ) < 2 + Real.arctan x by linarith) (show (0 : ℝ) < 2 - (1 - t) by linarith)]
    -- first x-derivative
    have h1 : ∀ y : ℝ, HasDerivAt (fun y => u (y, t)) ((1 - t) * (1 / (1 + y ^ 2))) y :=
      fun y => ((Real.hasDerivAt_arctan y).const_mul (1 - t)).const_add 10
    have hd1 : deriv (fun y => u (y, t)) = fun y => (1 - t) * (1 + y ^ 2)⁻¹ := by
      funext y
      rw [(h1 y).deriv, one_div]
    -- second x-derivative
    have hq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
      have h := ((hasDerivAt_id x).pow 2).const_add 1
      simpa using h
    have h2 : HasDerivAt (fun y : ℝ => (1 - t) * (1 + y ^ 2)⁻¹)
        ((1 - t) * (-(2 * x) / (1 + x ^ 2) ^ 2)) x :=
      (hq.inv (by positivity)).const_mul (1 - t)
    -- t-derivative
    have h3 : HasDerivAt (fun s => u (x, s)) (-1 * Real.arctan x) t :=
      (((hasDerivAt_id t).const_sub 1).mul_const (Real.arctan x)).const_add 10
    rw [hd1, h2.deriv, h3.deriv]
    show (1 - t) * (-(2 * x) / (1 + x ^ 2) ^ 2) +
        ((-2 * Real.arctan x + 2 * x * (1 - t) / (1 + x ^ 2) ^ 2) / (10 + (1 - t) * Real.arctan x)) *
          (10 + (1 - t) * Real.arctan x) - (-1 * Real.arctan x) = -Real.arctan x
    rw [div_mul_cancel₀ _ hU.ne']
    ring
  · intro a b hab
    show 10 + (1 - 0) * Real.arctan a ≤ 10 + (1 - 0) * Real.arctan b
    have := Real.arctan_strictMono.monotone hab
    linarith
  · intro t _ _ a b hab
    show -Real.arctan b ≤ -Real.arctan a
    have := Real.arctan_strictMono.monotone hab
    linarith
  · intro h
    have h01 : (10 : ℝ) + (1 - 2) * Real.arctan 0 ≤ 10 + (1 - 2) * Real.arctan 1 :=
      h (show (0 : ℝ) ≤ 1 by norm_num)
    rw [Real.arctan_zero, Real.arctan_one] at h01
    have := Real.pi_pos
    linarith
