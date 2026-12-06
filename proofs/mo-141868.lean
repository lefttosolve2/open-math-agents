import OMAStatements.S_mo_141868

/-!
Part 1: the pullback is `v` itself. Part 2: chain rule (`HasFDerivAt.comp_hasDerivAt`) and
uniqueness of derivatives. Part 3: direct computation. Joint work of MELBKIMT and Claude.
-/

theorem OMA.solution : type_of% @OMA.S_mo_141868.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ K push v dv hv hdv u pullback
    simp only [pullback, u, Equiv.symm_apply_apply]
    refine ⟨hv, ?_⟩
    have : deriv (fun t => v t) = dv := funext fun t => (hv t).deriv
    rw [this]
    exact hdv
  · intro X E _ _ D V u v du dv huv hD hu hv hcont
    have key : ∀ t x, du t x (1, 0) + du t x (0, V t x) = dv t x := by
      intro t x
      have h1 : HasDerivAt (fun s => (s, D s x)) ((1 : ℝ), V t x) t :=
        (hasDerivAt_id' t).prodMk (hD t x)
      have h2 : HasDerivAt ((fun p => u p) ∘ (fun s => (s, D s x))) (du t x (1, V t x)) t :=
        (hu t x).comp_hasDerivAt t h1
      have h3 : HasDerivAt (fun s => v s x) (du t x (1, V t x)) t := by
        have : ((fun p => u p) ∘ (fun s => (s, D s x))) = (fun s => v s x) :=
          funext fun s => huv s x
        rw [← this]
        exact h2
      have h4 := h3.unique (hv t x)
      have h5 : ((1 : ℝ), V t x) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), V t x) := by simp
      rw [← h4, h5, map_add]
    refine ⟨key, fun x => ?_⟩
    have : (fun t => du t x (1, 0) + du t x (0, V t x)) = fun t => dv t x :=
      funext fun t => key t x
    rw [this]
    exact hcont x
  · intro d w hd0 hdw hw D u
    refine ⟨fun x => by simp [D, hd0], fun t x => by simp [D, u], fun t x => (hdw t).const_add x,
      fun t x => (hdw t).const_sub x, fun t x => (hasDerivAt_id' x).sub_const (d t), ?_, ?_⟩
    · intro h
      apply hw
      convert h.neg using 1
      funext x
      simp
    · simp only [neg_add_cancel]
      exact continuous_const
