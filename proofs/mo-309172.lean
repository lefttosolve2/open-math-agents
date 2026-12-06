import OMAStatements.S_mo_309172

open OMA.S_mo_309172 in
theorem OMA.solution : type_of% @OMA.S_mo_309172.main := by
  classical
  refine ⟨fun V E R => rfl, ?_, ?_, ?_, ?_⟩
  · intro V E W F R Q
    funext a b
    cases a <;> cases b <;> rfl
  · intro V E R A B C D
    have h : NoCross (tr R) C B ↔ NoCross R B C :=
      ⟨fun h v hv e he => h e he v hv, fun h e he v hv => h v hv e he⟩
    unfold cut
    by_cases hc : NoCross R B C
    · rw [if_pos hc, if_pos (h.2 hc)]; rfl
    · rw [if_neg hc, if_neg (fun h' => hc (h.1 h'))]; rfl
  · intro V E R A C
    constructor
    · intro h e he v hv
      by_contra hA
      exact h v hA e he hv
    · intro h v hv e he hR
      exact hv (h he v hR)
  · intro V E R A
    intro C
    have h1 : NoCross R Aᶜ C := fun v hv e he hR => hv (he v hR)
    have h2 : NoCross (tr R) C Aᶜ := fun e he v hv hR => hv (he v hR)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold cut; rw [if_pos h1]
    · ext e
      constructor
      · intro he
        by_contra hn
        apply he
        intro v hR
        by_contra hv
        exact hn ⟨v, hv, hR⟩
      · rintro ⟨v, hv, hR⟩ he
        exact hv (he v hR)
    · intro D
      constructor
      · rintro h e ⟨v, hv, hR⟩
        by_contra he
        exact h e he v hv hR
      · intro h e he v hv hR
        exact he (h ⟨v, hv, hR⟩)
    · unfold cut; rw [if_pos h2]; rfl
