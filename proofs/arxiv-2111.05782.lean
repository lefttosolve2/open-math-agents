import OMAStatements.S_arxiv_2111_05782
import Mathlib

open OMA.S_arxiv_2111_05782

private lemma pathParity_comp {V : Type} [Quiver V]
    (ε : ∀ {u v : V}, Quiver.Hom u v → ZMod 2)
    {a b c : V} (p : Quiver.Path a b) (q : Quiver.Path b c) :
    pathParity ε (p.comp q) = pathParity ε p + pathParity ε q := by
  induction q with
  | nil => simp [pathParity]
  | cons q e ih =>
    simp only [Quiver.Path.comp_cons, pathParity, ih, add_assoc]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma pathParity_add_gauge {V : Type} [Quiver V]
    (ε₁ ε₂ : ∀ {u v : V}, Quiver.Hom u v → ZMod 2) (η : V → ZMod 2)
    (hη : ∀ (u v : V) (e : Quiver.Hom u v), ε₂ e = ε₁ e + η u + η v)
    {a b : V} (p : Quiver.Path a b) :
    pathParity ε₂ p = pathParity ε₁ p + η a + η b := by
  induction p with
  | nil =>
    simp only [pathParity, zero_add]
    rw [zmod2_add_self]
  | @cons u v p e ih =>
    simp only [pathParity, ih, hη u v e]
    calc pathParity ε₁ p + η a + η u + (ε₁ e + η u + η v)
        = pathParity ε₁ p + ε₁ e + η a + (η u + η u) + η v := by ring
      _ = pathParity ε₁ p + ε₁ e + η a + η v := by rw [zmod2_add_self, add_zero]

private lemma pathParity_diff {V : Type} [Quiver V]
    (ε₁ ε₂ : ∀ {u v : V}, Quiver.Hom u v → ZMod 2)
    {a b : V} (p : Quiver.Path a b) :
    pathParity (fun e => ε₁ e + ε₂ e) p = pathParity ε₁ p + pathParity ε₂ p := by
  induction p with
  | nil => simp [pathParity]
  | cons p e ih =>
    simp only [pathParity, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05782.main := by
  intro V _ source sink ε₁ ε₂ hreach
  constructor
  · rintro ⟨η, hbdry, hgauge⟩
    refine ⟨?_, ?_⟩
    · intro s t hs ht p
      rw [pathParity_add_gauge ε₁ ε₂ η hgauge p, hbdry s (Or.inl hs), hbdry t (Or.inr ht),
        add_zero, add_zero]
    · intro v p
      rw [pathParity_add_gauge ε₁ ε₂ η hgauge p, add_assoc, zmod2_add_self, add_zero]
  · rintro ⟨hst, _⟩
    let δ : ∀ {u v : V}, Quiver.Hom u v → ZMod 2 := fun e => ε₁ e + ε₂ e
    have hδ_st : ∀ s t, source s → sink t → ∀ p : Quiver.Path s t, pathParity δ p = 0 := by
      intro s t hs ht p
      rw [pathParity_diff, hst s t hs ht p, zmod2_add_self]
    have hwell : ∀ v, (∃ t, sink t ∧ Nonempty (Quiver.Path v t)) →
        ∀ s₁ s₂, source s₁ → source s₂ →
        ∀ (p₁ : Quiver.Path s₁ v) (p₂ : Quiver.Path s₂ v),
        pathParity δ p₁ = pathParity δ p₂ := by
      intro v ⟨t, ht, ⟨q⟩⟩ s₁ s₂ hs₁ hs₂ p₁ p₂
      have h1 := hδ_st s₁ t hs₁ ht (p₁.comp q)
      have h2 := hδ_st s₂ t hs₂ ht (p₂.comp q)
      rw [pathParity_comp] at h1 h2
      have h3 : pathParity δ p₁ + pathParity δ q = pathParity δ p₂ + pathParity δ q := h1.trans h2.symm
      exact add_right_cancel h3
    classical
    let hasBoth (v : V) : Prop :=
      (∃ s, source s ∧ Nonempty (Quiver.Path s v)) ∧
      (∃ t, sink t ∧ Nonempty (Quiver.Path v t))
    let η : V → ZMod 2 := fun v =>
      if h : hasBoth v then
        pathParity δ (Classical.choice (Classical.choose_spec h.1).2)
      else 0
    have hη_eq : ∀ {v s : V}, hasBoth v → source s → ∀ (p : Quiver.Path s v),
        η v = pathParity δ p := by
      intro v s hv hs p
      simp only [η, dif_pos hv]
      exact hwell v hv.2 _ s (Classical.choose_spec hv.1).1 hs _ p
    refine ⟨η, ?_, ?_⟩
    · intro v hv
      by_cases hboth : hasBoth v
      · rcases hv with hs | ht
        · rw [hη_eq hboth hs Quiver.Path.nil]
          rfl
        · obtain ⟨s, hs, ⟨p⟩⟩ := hboth.1
          rw [hη_eq hboth hs p]
          exact hδ_st s v hs ht p
      · simp [η, hboth]
    · intro u v e
      obtain ⟨s, t, hs, ht, ⟨p⟩, ⟨q⟩⟩ := hreach u v e
      have hbu : hasBoth u :=
        ⟨⟨s, hs, ⟨p⟩⟩, ⟨t, ht, ⟨(Quiver.Path.nil.cons e).comp q⟩⟩⟩
      have hbv : hasBoth v :=
        ⟨⟨s, hs, ⟨p.cons e⟩⟩, ⟨t, ht, ⟨q⟩⟩⟩
      have hu : η u = pathParity δ p := hη_eq hbu hs p
      have hv : η v = pathParity δ (p.cons e) := hη_eq hbv hs (p.cons e)
      have hdiff : η v = η u + δ e := by
        rw [hv, pathParity, hu]
      calc ε₂ e = ε₁ e + (ε₁ e + ε₂ e) := by rw [← add_assoc, zmod2_add_self, zero_add]
        _ = ε₁ e + δ e := rfl
        _ = ε₁ e + η u + (η u + δ e) := by
            calc ε₁ e + δ e = ε₁ e + (η u + η u) + δ e := by rw [zmod2_add_self, add_zero]
              _ = ε₁ e + η u + (η u + δ e) := by ring
        _ = ε₁ e + η u + η v := by rw [← hdiff]
