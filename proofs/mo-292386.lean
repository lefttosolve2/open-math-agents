import OMAStatements.S_mo_292386

theorem OMA.solution : type_of% @OMA.S_mo_292386.main := by
  intro K V G _ _ _ _ ρ hρ h
  have claim (g : G) (hg : g ≠ 1) (hs : g*g = 1) : (↑(ρ g) : Module.End K V) = -1 := by
    let R := Module.End K V
    let A : R := ρ g
    have hAA : A*A = 1 := by
      change (↑(ρ g * ρ g) : R) = 1
      rw [← map_mul, hs, map_one, Units.val_one]
    obtain ⟨c,k,hc⟩ := h g 1
    rw [map_one, Units.val_one] at hc
    change A + 1 = c • (↑(ρ k) : R) at hc
    have e : (A+1)*(A-1) = 0 := by
      rw [show (A+1)*(A-1) = A*A-1 by simp [mul_sub, add_mul]; abel, hAA, sub_self]
    by_cases h0 : c = 0
    · exact eq_neg_iff_add_eq_zero.mpr (by simpa [h0] using hc)
    · rw [hc, smul_mul_assoc, smul_eq_zero] at e
      have he := e.resolve_left h0
      have ha : A-1 = 0 := (ρ k).isUnit.mul_right_cancel (by simpa using he)
      have hU : ρ g = ρ 1 := by apply Units.ext; simpa [A] using sub_eq_zero.mp ha
      exact (hg (hρ hU)).elim
  intro g h hgn hhn hg hh
  apply hρ
  apply Units.ext
  exact (claim g hgn hg).trans (claim h hhn hh).symm
