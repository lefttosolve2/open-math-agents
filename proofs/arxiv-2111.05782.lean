import OMAStatements.S_arxiv_2111_05782

open OMA.S_arxiv_2111_05782

private lemma parity_comp {V : Type} [Quiver V]
    (ε : ∀ {u v : V}, Quiver.Hom u v → ZMod 2) {u v w : V}
    (p : Quiver.Path u v) (q : Quiver.Path v w) :
    pathParity ε (p.comp q) = pathParity ε p + pathParity ε q := by
  induction q with
  | nil => simp [pathParity]
  | cons q e ih => rw [Quiver.Path.comp_cons, pathParity, pathParity, ih, add_assoc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05782.main := by
  classical
  intro V inst source sink ε₁ ε₂ cover
  constructor
  · rintro ⟨η, hboundary, hedge⟩
    have hpath {u v : V} (p : Quiver.Path u v) :
        pathParity ε₂ p = pathParity ε₁ p + (η u + η v) := by
      induction p with
      | nil => simp [pathParity, ZModModule.add_self]
      | @cons v w p e ih =>
        simp only [pathParity, ih, hedge v w e]
        linear_combination ZModModule.add_self (η v)
    exact ⟨fun s t hs ht p => by
        rw [hpath p, hboundary s (.inl hs), hboundary t (.inr ht), add_zero, add_zero],
      fun v p => by rw [hpath p, ZModModule.add_self, add_zero]⟩
  · rintro ⟨hpaths, _⟩
    let witness (v : V) (r : ZMod 2) : Prop :=
      ∃ s t, source s ∧ sink t ∧
        ∃ p : Quiver.Path s v, Nonempty (Quiver.Path v t) ∧
          r = pathParity ε₂ p - pathParity ε₁ p
    let η (v : V) : ZMod 2 := if h : ∃ r, witness v r then h.choose else 0
    have value {s v t : V} (hs : source s) (ht : sink t)
        (p : Quiver.Path s v) (q : Quiver.Path v t) :
        η v = pathParity ε₂ p - pathParity ε₁ p := by
      have h : ∃ r, witness v r := ⟨_, s, t, hs, ht, p, ⟨q⟩, rfl⟩
      obtain ⟨s', _, hs', _, p', _, hp'⟩ := h.choose_spec
      have h₁ := hpaths s t hs ht (p.comp q)
      have h₂ := hpaths s' t hs' ht (p'.comp q)
      simp only [parity_comp] at h₁ h₂
      change (if h' : ∃ r, witness v r then h'.choose else 0) = _
      rw [dif_pos h, hp']
      linear_combination h₁ - h₂
    refine ⟨η, ?_, ?_⟩
    · intro v hv
      by_cases h : ∃ r, witness v r
      · obtain ⟨s, t, hs, ht, p, ⟨q⟩, _⟩ := h.choose_spec
        rcases hv with hv | hv
        · simpa [pathParity] using value hv ht Quiver.Path.nil q
        · simpa [hpaths s v hs hv p] using value hs hv p Quiver.Path.nil
      · simp [η, h]
    · intro u v e
      obtain ⟨s, t, hs, ht, ⟨p⟩, ⟨q⟩⟩ := cover u v e
      rw [value hs ht p (e.toPath.comp q), value hs ht (p.cons e) q]
      simp only [pathParity]
      linear_combination -(ZModModule.add_self (pathParity ε₂ p - pathParity ε₁ p))
