import OMAStatements.S_mo_225548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have hkpos : (0 : ℝ) < 1 + k ^ 2 := by nlinarith [sq_nonneg k]
  have hz : ((1 + k ^ 2 : ℝ) : ℂ) * z ^ 2 = 1 := by
    have hk : ((k : ℂ) * z) ^ 2 = (k : ℂ) ^ 2 * z ^ 2 := by ring
    rw [hk] at h
    have hcast : (1 : ℂ) + (k : ℂ) ^ 2 = ((1 + k ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have h' : (1 + (k : ℂ) ^ 2) * z ^ 2 = 1 := by linear_combination h
    rwa [hcast] at h'
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [Complex.mul_re, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    pow_two, Complex.mul_im] at hre him
  have him' : z.re * z.im = 0 := by
    have : (2 * (1 + k ^ 2)) * (z.re * z.im) = 0 := by nlinarith [him]
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  by_contra hne
  have hre0 : z.re = 0 := by
    rcases mul_eq_zero.mp him' with h' | h'
    · exact h'
    · exact absurd h' hne
  rw [hre0] at hre
  nlinarith [hre, hkpos, sq_pos_of_ne_zero hne]
