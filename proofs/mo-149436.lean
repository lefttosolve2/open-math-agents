import OMAStatements.S_mo_149436
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_149436.main := by
  dsimp only
  have hsq : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -t ^ 2) (-(2 * x)) x := by
    intro x
    have h := (hasDerivAt_pow 2 x).neg
    have h' : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * x ^ (2 - 1))) x := h
    convert h' using 1
    ring
  have hf : ∀ x : ℝ, HasDerivAt (fun t : ℝ => 3 * Real.exp (-t ^ 2)) (-6 * x * Real.exp (-x ^ 2)) x := by
    intro x
    have h := ((hsq x).exp).const_mul (3 : ℝ)
    have hval : 3 * (Real.exp (-x ^ 2) * -(2 * x)) = -6 * x * Real.exp (-x ^ 2) := by ring
    rwa [hval] at h
  have hdf : deriv (fun t : ℝ => 3 * Real.exp (-t ^ 2)) = fun x => -6 * x * Real.exp (-x ^ 2) := by
    ext x; exact (hf x).deriv
  have hd2 : HasDerivAt (fun x : ℝ => -6 * x * Real.exp (-x ^ 2)) (-6) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => -6 * x) (-6) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-6 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) 0 0 := by
      simpa using (hsq 0).exp
    have hmul : HasDerivAt (fun x : ℝ => -6 * x * Real.exp (-x ^ 2))
        (-6 * Real.exp (-0 ^ 2) + -6 * 0 * 0) 0 := h1.mul h2
    have hval : -6 * Real.exp (-0 ^ 2) + -6 * 0 * 0 = (-6 : ℝ) := by norm_num
    rwa [hval] at hmul
  refine ⟨by norm_num, fun x => ?_, ?_⟩
  · have : Real.exp (-x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  · rw [hdf, hd2.deriv]
    norm_num
