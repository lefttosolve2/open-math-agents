import OMAStatements.S_mo_470893

theorem OMA.solution : type_of% @OMA.S_mo_470893.main := by
  intro G A _ _ α f
  constructor
  · intro hf
    let s : G →* (Multiplicative A ⋊[α] G) :=
      { toFun := fun g => ⟨Multiplicative.ofAdd (f g), g⟩
        map_one' := by
          apply SemidirectProduct.ext
          · have hα1 : α 1 = 1 := map_one α
            have h := hf 1 1
            rw [one_mul] at h
            rw [hα1] at h
            have hf1_add : f 1 = f 1 + f 1 := by simpa using h
            have hf1 : f 1 = 0 := by
              have hsub : f 1 - f 1 = (f 1 + f 1) - f 1 := congrArg (fun x => x - f 1) hf1_add
              have hsub' : (f 1 + f 1) - f 1 = f 1 := by simp
              have h0 : f 1 - f 1 = f 1 := hsub.trans hsub'
              have hzero : f 1 - f 1 = 0 := sub_self (f 1)
              have h01 : 0 = f 1 := hzero.symm.trans h0
              exact h01.symm
            rw [hf1]
            simp
          · rfl
        map_mul' := by
          intro g h
          apply SemidirectProduct.ext
          · have h := congrArg Multiplicative.ofAdd (hf g h)
            simpa [map_add] using h
          · rfl }
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · ext g
      simp [s]
    · intro g
      simp [s]
    · intro t ht
      ext g
      · have hleft_t : (t g).left = Multiplicative.ofAdd (f g) := by
          ext
          exact ht.2 g
        show (t g).left = (s g).left
        rw [hleft_t]
        rfl
      · have hright_t : (t g).right = g := congrArg (fun m => m g) ht.1
        show (t g).right = (s g).right
        rw [hright_t]
        rfl
  · rintro ⟨s, ⟨hs1, hs2⟩, _⟩ g h
    have hmul : s (g * h) = s g * s h := map_mul s g h
    have hl : (s (g * h)).left.toAdd = f (g * h) := hs2 (g * h)
    rw [hmul] at hl
    have hr : ∀ x, (s x).right = x := fun x => congrArg (fun m => m x) hs1
    have hleft : ∀ x, (s x).left = Multiplicative.ofAdd (f x) := by
      intro x
      ext
      exact hs2 x
    have hL : (s g * s h).left.toAdd =
        (s g).left.toAdd + ((α (s g).right) (s h).left).toAdd := rfl
    have hl2 : (s g).left.toAdd + ((α (s g).right) (s h).left).toAdd =
        f (g * h) := by
      rw [← hL]
      exact hl
    have hfinal : f g + (α g (Multiplicative.ofAdd (f h))).toAdd = f (g * h) := by
      rw [hs2, hr, hleft] at hl2
      exact hl2
    exact hfinal.symm
