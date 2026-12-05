import OMAStatements.S_mo_194317
import Mathlib

/-!
Take `Z s = 2 * riemannZeta (2 * s)` and `C s = 2 * completedRiemannZeta (2 * s)`.
The Dirichlet series follows from `zeta_eq_tsum_one_div_nat_add_one_cpow` with
`(n + 1) ^ (2 * s) = ((n + 1) ^ 2) ^ s`, the completion from `riemannZeta_def_of_ne_zero`,
and the functional equation from `completedRiemannZeta_one_sub`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_194317.main := by
  refine ⟨fun s => 2 * riemannZeta (2 * s), fun s => 2 * completedRiemannZeta (2 * s),
    fun s hs => ?_, fun _ => rfl, fun s hs => ?_, fun s => ?_⟩
  · have h1 : 1 < (2 * s).re := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
      linarith
    show 2 * riemannZeta (2 * s) = _
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have h2 : ((n : ℂ) + 1) ^ (2 * s) = (((n : ℂ) + 1) ^ (2 : ℕ)) ^ s := by
      exact_mod_cast Complex.natCast_cpow_natCast_mul (n + 1) 2 s
    rw [h2, mul_one_div]
  · have h0 : 0 < (2 * s).re := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
      linarith
    have hG := Complex.Gammaℝ_ne_zero_of_re_pos h0
    have hs0 : 2 * s ≠ 0 := fun h => by
      rw [h] at h0
      simp at h0
    show 2 * completedRiemannZeta (2 * s) = Complex.Gammaℝ (2 * s) * (2 * riemannZeta (2 * s))
    rw [riemannZeta_def_of_ne_zero hs0]
    linear_combination (-(2 * completedRiemannZeta (2 * s))) * mul_inv_cancel₀ hG
  · show 2 * completedRiemannZeta (2 * (1 / 2 - s)) = 2 * completedRiemannZeta (2 * s)
    rw [← completedRiemannZeta_one_sub (2 * s)]
    congr 2
    ring
