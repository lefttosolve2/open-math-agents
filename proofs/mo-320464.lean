import OMAStatements.S_mo_320464

theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hp
  rw [Finset.card_le_one]
  intro r hr s hs
  have hpr : p.eval r = 0 := (Finset.mem_filter.mp hr).2
  have hps : p.eval s = 0 := (Finset.mem_filter.mp hs).2
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hpr
  have hnotu : ¬ IsUnit (Polynomial.X - Polynomial.C r) := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at h0
    omega
  have hqu : IsUnit q := (hp.isUnit_or_isUnit hq).resolve_left hnotu
  have hqs_ne : q.eval s ≠ 0 := (hqu.map (Polynomial.evalRingHom s)).ne_zero
  have hsr : s - r = 0 := by
    have := congrArg (Polynomial.eval s) hq
    simp [hps] at this
    exact this.resolve_right hqs_ne
  omega
