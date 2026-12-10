import OMAStatements.S_mo_252470

theorem OMA.solution : type_of% @OMA.S_mo_252470.main := by
  intro X T _ _ J g F hJ hg hiso pos halt htype a
  constructor
  · intro h x u hu
    have hp := pos x u hu
    rw [h x u (J x u), hiso x u u]
    field_simp
  · intro h x
    have hQ : ∀ u : T x, F x u (J x u) = a * g x u u := by
      intro u
      by_cases hu : u = 0
      · subst hu
        simp
      · have hp := pos x u hu
        have := h x u hu
        rw [div_eq_iff hp.ne'] at this
        exact this
    have hB : ∀ u v : T x, F x u (J x v) = a * g x u v := by
      intro u v
      have h1 := hQ (u + v)
      simp only [map_add, LinearMap.add_apply] at h1
      have h2 := hQ u
      have h3 := hQ v
      have h4 : F x v (J x u) = F x u (J x v) := by
        rw [halt x v (J x u), ← htype x (J x u) v, hJ x u]
        simp
      have h5 := hg x v u
      linear_combination (h1 - h2 - h3 - h4 + a * h5) / 2
    intro u w
    have hw : w = J x (-(J x w)) := by
      rw [map_neg, hJ x w, neg_neg]
    have e1 : F x u w = a * g x u (-(J x w)) := by
      conv_lhs => rw [hw]
      exact hB u (-(J x w))
    have e2 : g x (J x u) w = - g x u (J x w) := by
      rw [← hiso x (J x u) w, hJ x u]
      simp
    rw [e1, e2]
    simp
