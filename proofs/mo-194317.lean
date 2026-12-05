import OMAStatements.S_mo_194317
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194317.main := by
  refine ⟨fun s => 2 * riemannZeta (2 * s), fun s => 2 * completedRiemannZeta (2 * s),
    ?_, ?_, ?_, ?_⟩
  · intro s hs
    have h1 : 1 < (2 * s).re := by
      have : (2 * s).re = 2 * s.re := by simp
      rw [this]; linarith
    show 2 * riemannZeta (2 * s) = _
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have key : (((n : ℂ) + 1) ^ (2 : ℕ)) ^ s = ((n : ℂ) + 1) ^ (2 * s) := by
      have hc : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [hc, pow_two, Complex.natCast_mul_natCast_cpow, ← Complex.cpow_add _ _ hne, two_mul]
    rw [key]
    ring
  · intro s
    rfl
  · intro s hs
    have h0 : 0 < (2 * s).re := by
      have : (2 * s).re = 2 * s.re := by simp
      rw [this]; linarith
    have hne : (2 * s) ≠ 0 := by
      intro h
      rw [h] at h0
      simp at h0
    have hG : (2 * s).Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h0
    show 2 * completedRiemannZeta (2 * s) = (2 * s).Gammaℝ * (2 * riemannZeta (2 * s))
    rw [riemannZeta_def_of_ne_zero hne]
    field_simp
  · intro s
    show 2 * completedRiemannZeta (2 * (1 / 2 - s)) = 2 * completedRiemannZeta (2 * s)
    have h : (2 : ℂ) * (1 / 2 - s) = 1 - 2 * s := by ring
    rw [h, completedRiemannZeta_one_sub]
