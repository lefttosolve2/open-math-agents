import OMAStatements.S_mo_141868

theorem OMA.solution : type_of% @OMA.S_mo_141868.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ K push v dv hv hcont
    simp only [Equiv.symm_apply_apply]
    exact ⟨hv, by simpa only [show deriv v = dv from funext fun t => (hv t).deriv] using hcont⟩
  · intro X E _ _ D V u v du dv huv hD hu hv hcont
    have h (t : ℝ) (x : X) : du t x (1, 0) + du t x (0, V t x) = dv t x := by
      have hprod : HasDerivAt (fun s => (s, D s x)) (1, V t x) t :=
        (hasDerivAt_id t).prodMk (hD t x)
      have hd := HasFDerivAt.comp_hasDerivAt t (hu t x) hprod
      have heq : (fun s => u (s, D s x)) = fun s => v s x := funext fun s => huv s x
      change HasDerivAt (fun s => u (s, D s x)) _ t at hd
      rw [heq] at hd
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      exact hd.unique (hv t x)
    exact ⟨h, fun x => by simpa only [h] using hcont x⟩
  · intro d w hd0 hd hn
    dsimp only
    refine ⟨?_, ?_, fun t x => (hd t).const_add x, fun t x => (hd t).const_sub x,
      ?_, ?_, ?_⟩
    · intro x
      simp [hd0]
    · intro t x
      simp
    · intro t x
      exact (hasDerivAt_id x).sub_const (d t)
    · intro h
      apply hn
      have hneg : Continuous (fun t => - -w t) := h.neg
      simpa only [neg_neg] using hneg
    · simp only [neg_add_cancel]
      exact continuous_const
