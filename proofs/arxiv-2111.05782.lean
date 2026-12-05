import OMAStatements.S_arxiv_2111_05782

namespace OMA.P_arxiv_2111_05782

open OMA.S_arxiv_2111_05782

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma pathParity_comp {V : Type} [Quiver V] (ε : ∀ {u v : V}, Quiver.Hom u v → ZMod 2)
    {u v w : V} (p : Quiver.Path u v) (q : Quiver.Path v w) :
    pathParity ε (p.comp q) = pathParity ε p + pathParity ε q := by
  induction q with
  | nil =>
    simp [Quiver.Path.comp, pathParity]
  | cons q e ih =>
    simp only [Quiver.Path.comp, pathParity, ih, add_assoc]

private lemma pathParity_gauge {V : Type} [Quiver V]
    (ε₁ ε₂ : ∀ {u v : V}, Quiver.Hom u v → ZMod 2) (η : V → ZMod 2)
    (hgauge : ∀ (u v : V) (e : Quiver.Hom u v), ε₂ e = ε₁ e + η u + η v)
    {u v : V} (p : Quiver.Path u v) :
    pathParity ε₂ p = pathParity ε₁ p + η u + η v := by
  induction p with
  | nil =>
    simp only [pathParity, zero_add]
    exact (zmod2_add_self (η u)).symm
  | @cons w z p e ih =>
    simp only [pathParity, ih, hgauge w z e]
    calc
      pathParity ε₁ p + η u + η w + (ε₁ e + η w + η z)
          = pathParity ε₁ p + ε₁ e + η u + (η w + η w) + η z := by ring
      _ = pathParity ε₁ p + ε₁ e + η u + η z := by rw [zmod2_add_self, add_zero]

theorem solution : type_of% @OMA.S_arxiv_2111_05782.main := by
  intro V _ source sink ε₁ ε₂ hreach
  constructor
  · rintro ⟨η, hbdry, hgauge⟩
    constructor
    · intro s t hs ht p
      rw [pathParity_gauge ε₁ ε₂ η hgauge p, hbdry s (Or.inl hs), hbdry t (Or.inr ht),
        add_zero, add_zero]
    · intro v p
      rw [pathParity_gauge ε₁ ε₂ η hgauge p, add_assoc, zmod2_add_self, add_zero]
  · rintro ⟨hst, _⟩
    let δ : ∀ {u v : V}, Quiver.Hom u v → ZMod 2 := fun e => ε₂ e + ε₁ e
    have hpath_δ : ∀ {u v : V} (p : Quiver.Path u v),
        pathParity δ p = pathParity ε₂ p + pathParity ε₁ p := by
      intro u v p
      induction p with
      | nil => simp [pathParity]
      | cons p e ih =>
        simp only [pathParity, δ, ih]
        ring
    have hst_δ : ∀ s t, source s → sink t → ∀ p : Quiver.Path s t, pathParity δ p = 0 := by
      intro s t hs ht p
      rw [hpath_δ, hst s t hs ht p, zmod2_add_self]
    have hwell : ∀ {v : V} {s₁ s₂ t : V}, source s₁ → source s₂ → sink t →
        ∀ (p₁ : Quiver.Path s₁ v) (p₂ : Quiver.Path s₂ v) (q : Quiver.Path v t),
          pathParity δ p₁ = pathParity δ p₂ := by
      intro v s₁ s₂ t hs₁ hs₂ ht p₁ p₂ q
      have h1 : pathParity δ p₁ + pathParity δ q = 0 := by
        rw [← pathParity_comp]
        exact hst_δ s₁ t hs₁ ht (p₁.comp q)
      have h2 : pathParity δ p₂ + pathParity δ q = 0 := by
        rw [← pathParity_comp]
        exact hst_δ s₂ t hs₂ ht (p₂.comp q)
      calc
        pathParity δ p₁ = pathParity δ p₁ + (pathParity δ q + pathParity δ q) := by
          rw [zmod2_add_self, add_zero]
        _ = (pathParity δ p₁ + pathParity δ q) + pathParity δ q := by ring
        _ = (pathParity δ p₂ + pathParity δ q) + pathParity δ q := by rw [h1, h2]
        _ = pathParity δ p₂ + (pathParity δ q + pathParity δ q) := by ring
        _ = pathParity δ p₂ := by rw [zmod2_add_self, add_zero]
    classical
    let η : V → ZMod 2 := fun v =>
      if h : ∃ s, source s ∧ Nonempty (Quiver.Path s v) then
        pathParity δ (Classical.choice h.choose_spec.2)
      else 0
    have hη_eq : ∀ {v s t : V}, source s → sink t →
        ∀ (p : Quiver.Path s v), Nonempty (Quiver.Path v t) → η v = pathParity δ p := by
      intro v s t hs ht p ⟨q⟩
      have hex : ∃ s', source s' ∧ Nonempty (Quiver.Path s' v) := ⟨s, hs, ⟨p⟩⟩
      simp only [η, dif_pos hex]
      exact hwell hex.choose_spec.1 hs ht (Classical.choice hex.choose_spec.2) p q
    refine ⟨η, ?_, ?_⟩
    · intro v hv
      rcases hv with hsrc | hsnk
      · by_cases hex : ∃ s, source s ∧ Nonempty (Quiver.Path s v)
        · simp only [η, dif_pos hex]
          have hcases : ∀ {u w : V} (p : Quiver.Path u w),
              pathParity δ p = 0 ∨ ∃ (z : V) (p' : Quiver.Path u z) (e : Quiver.Hom z w),
                p = p'.cons e := by
            intro u w p
            cases p with
            | nil => exact Or.inl rfl
            | cons p' e => exact Or.inr ⟨_, p', e, rfl⟩
          rcases hcases (Classical.choice hex.choose_spec.2) with h0 | ⟨u, p', e, hp⟩
          · exact h0
          · rw [hp]
            obtain ⟨_, t, _, ht, _, hvt⟩ := hreach u v e
            have h1 := hwell hex.choose_spec.1 hsrc ht (p'.cons e) Quiver.Path.nil
              (Classical.choice hvt)
            simpa [pathParity] using h1
        · simp [η, dif_neg hex]
      · by_cases hex : ∃ s, source s ∧ Nonempty (Quiver.Path s v)
        · simp only [η, dif_pos hex]
          exact hst_δ hex.choose v hex.choose_spec.1 hsnk (Classical.choice hex.choose_spec.2)
        · simp [η, dif_neg hex]
    · intro u v e
      obtain ⟨s, t, hs, ht, ⟨psu⟩, ⟨qvt⟩⟩ := hreach u v e
      have hηu : η u = pathParity δ psu :=
        hη_eq hs ht psu ⟨(Quiver.Path.nil.cons e).comp qvt⟩
      have hηv : η v = pathParity δ (psu.cons e) :=
        hη_eq hs ht (psu.cons e) ⟨qvt⟩
      have hδe : δ e = η u + η v := by
        rw [hηu, hηv, pathParity]
        calc
          δ e = (pathParity δ psu + pathParity δ psu) + δ e := by
            rw [zmod2_add_self, zero_add]
          _ = pathParity δ psu + (pathParity δ psu + δ e) := by ring
      calc
        ε₂ e = ε₂ e + (ε₁ e + ε₁ e) := by rw [zmod2_add_self, add_zero]
        _ = ε₁ e + δ e := by dsimp only [δ]; ring
        _ = ε₁ e + η u + η v := by rw [hδe]; ring

end OMA.P_arxiv_2111_05782

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05782.main :=
  OMA.P_arxiv_2111_05782.solution
