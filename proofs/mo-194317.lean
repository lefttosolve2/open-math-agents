import OMAStatements.S_mo_194317
open OMA.S_mo_194317
namespace OMAAux_S_mo_194317
open Complex
theorem main_aux :
    ∃ Z C : ℂ → ℂ,
      (∀ s : ℂ, 1 / 2 < s.re →
        Z s = ∑' n : ℕ, (2 : ℂ) / (((n : ℂ) + 1) ^ (2 : ℕ)) ^ s) ∧
      (∀ s : ℂ, Z s = 2 * riemannZeta (2 * s)) ∧
      (∀ s : ℂ, 1 / 2 < s.re → C s = (2 * s).Gammaℝ * Z s) ∧
      (∀ s : ℂ, C (1 / 2 - s) = C s)  := by
  refine ⟨fun s => 2 * riemannZeta (2 * s), fun s => 2 * completedRiemannZeta (2 * s), ?_, ?_, ?_, ?_⟩
  · intro s hs
    have h2 : 1 < (2 * s).re := by
      simp
      linarith
    show 2 * riemannZeta (2 * s) = _
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h2, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [mul_one_div]
    congr 1
    have hx : ((n:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have e : (((n:ℂ) + 1) ^ 2) ^ s = ((n:ℂ) + 1) ^ s * ((n:ℂ) + 1) ^ s := by
      have := Complex.mul_cpow_ofReal_nonneg (a := (n:ℝ) + 1) (b := (n:ℝ) + 1)
        (by positivity) (by positivity) s
      push_cast at this
      rw [pow_two, this]
    rw [e, ← cpow_add _ _ hx, two_mul]
  · intro s; rfl
  · intro s hs
    have h2 : 1 < (2 * s).re := by
      simp
      linarith
    have h0 : (2 * s) ≠ 0 := by
      intro h
      rw [h] at h2
      simp at h2
      linarith
    have hG : Gammaℝ (2 * s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
    show 2 * completedRiemannZeta (2 * s) = Gammaℝ (2 * s) * (2 * riemannZeta (2 * s))
    rw [riemannZeta_def_of_ne_zero h0]
    field_simp
  · intro s
    show 2 * completedRiemannZeta (2 * (1/2 - s)) = 2 * completedRiemannZeta (2 * s)
    rw [show 2 * (1/2 - s) = 1 - 2 * s by ring, completedRiemannZeta_one_sub]
end OMAAux_S_mo_194317

theorem OMA.solution : type_of% @OMA.S_mo_194317.main := by exact @OMAAux_S_mo_194317.main_aux
