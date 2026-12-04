import OMAStatements.S_mo_444926

theorem OMA.solution : type_of% @OMA.S_mo_444926.main := by
  intro α ha m n p q h
  have he : n = q := by
    by_contra hne
    have hsq : (n:ℤ)^2 ≠ (q:ℤ)^2 := by
      intro hs
      have : n^2 = q^2 := by exact_mod_cast hs
      exact hne ((sq_eq_sq₀ (Nat.zero_le n) (Nat.zero_le q)).mp this)
    apply (irrational_iff_ne_rational α).mp ha ((p:ℤ)^2-(m:ℤ)^2) ((n:ℤ)^2-(q:ℤ)^2) (sub_ne_zero.mpr hsq)
    push_cast
    apply (eq_div_iff ?_).mpr
    · linarith
    · exact sub_ne_zero.mpr (by exact_mod_cast hsq)
  subst q
  have hs : (m:ℝ)^2 = (p:ℝ)^2 := by linarith
  exact ⟨by exact_mod_cast (show (m:ℝ) = p by nlinarith [Nat.cast_nonneg (α:=ℝ) m, Nat.cast_nonneg (α:=ℝ) p]), rfl⟩
