import OMAStatements.S_mo_293590
open MulAction

theorem OMA.solution : type_of% @OMA.S_mo_293590.main := by
  constructor
  · intro G A B X _ _ _ _ _ _ _ a₀ q move onto act rel cont
    have fixed (b : B) : q a₀ b 0 ∈ fixedPoints G X := by
      rw [mem_fixedPoints]
      intro g
      rw [act, rel]
      exact ⟨Or.inl rfl, Or.inr rfl⟩
    let j : B → ↥(fixedPoints G X) := fun b => ⟨_, fixed b⟩
    have cj : Continuous j := cont.subtype_mk fixed
    have bij : Function.Bijective j := by
      constructor
      · intro b c e
        have h : q a₀ b 0 = q a₀ c 0 := congrArg Subtype.val e
        have h01 : (0 : unitInterval) ≠ 1 :=
          fun he => zero_ne_one (α := ℝ) (congrArg Subtype.val he)
        exact ((rel _ _ _ _ _).mp h).2.resolve_left h01
      · rintro ⟨x, hx⟩
        obtain ⟨a,b,t,rfl⟩ := onto x
        obtain ⟨g, hg⟩ := move a
        have h := mem_fixedPoints.mp hx g
        rw [act, rel] at h
        have ht := h.1.resolve_right hg
        subst t
        refine ⟨b, Subtype.ext ?_⟩
        exact (rel a₀ b a b 0).mpr ⟨Or.inl rfl, Or.inr rfl⟩
    exact ⟨(Equiv.ofBijective j bij).toHomeomorphOfContinuousClosed cj cj.isClosedMap⟩
  · intro D H U V _ _ _ _ f s i p back loop
    refine ⟨s.comp f, ?_⟩
    intro y h
    have bad := (ContinuousMap.Homotopic.refl p).comp h
    have eq : p.comp (i.comp (s.comp f)) = f := ContinuousMap.ext fun z => back (f z)
    rw [eq] at bad
    exact loop (p y) bad
