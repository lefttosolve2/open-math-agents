import OMAStatements.S_mo_327765
open Filter MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_327765.main := by
  intro M _ _ T x y B r step
  constructor
  · intro W μ finite measurable pos inv
    obtain ⟨p, hp, n, hn, ret⟩ :=
      inv.conservative.exists_mem_iterate_mem measurable.nullMeasurableSet pos
    have hr : 0 < r := by linarith [hp.2.1, hp.2.2]
    have bound (k : ℕ) : T^[k+1] p ∈ B ∧ x (T^[k+1] p) < r/2 := by
      induction k with
      | zero =>
        change T p ∈ B ∧ x (T p) < r/2
        obtain ⟨inB, eq⟩ := step p hp.1
        exact ⟨inB, by linarith [hp.2.2]⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨inB, eq⟩ := step _ ih.1
        exact ⟨inB, by linarith [ih.2]⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact (bound k).2.not_ge ret.2.1.le
  · intro S ne compact cy nofix curves
    obtain ⟨p, hp, mx⟩ := compact.exists_isMaxOn ne cy
    obtain ⟨γ,d,h0,hS,hd,der⟩ := curves p hp (nofix p hp)
    have m : IsLocalMax (y ∘ γ) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      change y (γ t) ≤ y (γ 0)
      rw [h0]
      exact mx (hS t)
    exact hd (m.hasDerivAt_eq_zero der)
