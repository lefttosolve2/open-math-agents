import OMAStatements.S_mo_460672
import Mathlib

open ModularForm in
theorem OMA.solution : type_of% @OMA.S_mo_460672.main := by
  have hS : E₆ UpperHalfPlane.I = 0 := by
    have h2 : (⇑E₆ ∣[(6:ℤ)] ModularGroup.S) = ⇑E₆ := by
      have := SlashInvariantFormClass.slash_action_eq E₆ (ModularGroup.S : GL (Fin 2) ℝ) ?_
      · exact this
      · exact ⟨ModularGroup.S, rfl⟩
    have h3 := congrFun h2 UpperHalfPlane.I
    rw [SlashInvariantForm.slash_S_apply] at h3
    have hp : (⟨(-(UpperHalfPlane.I : ℂ))⁻¹, by simp⟩ : UpperHalfPlane) = UpperHalfPlane.I := by
      ext; simp
    have h4 : ((UpperHalfPlane.I : ℂ)) ^ (-6 : ℤ) = -1 := by
      rw [zpow_neg]; norm_num [show (6:ℤ) = ((6:ℕ):ℤ) by rfl, zpow_natCast, pow_succ, pow_mul]
    rw [hp, h4] at h3
    linear_combination (-1/2 : ℂ) * h3
  refine ⟨EisensteinSeries.E_ne_zero (by norm_num) ⟨3, rfl⟩, ?_⟩
  rintro ⟨N, r, c, hN, hc, h⟩
  have := h UpperHalfPlane.I
  rw [hS] at this
  have hne : c * ∏ d ∈ N.divisors, (eta ((d : ℂ) * ((UpperHalfPlane.I : UpperHalfPlane) : ℂ))) ^ (r d) ≠ 0 := by
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun d hd => zpow_ne_zero _ (eta_ne_zero ?_))
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    show 0 < (((d : ℂ) * ((UpperHalfPlane.I : UpperHalfPlane) : ℂ))).im
    simp [hd0]
  exact hne this.symm
