import OMAStatements.S_arxiv_2111_05782
import Mathlib

open OMA.S_arxiv_2111_05782

theorem OMA.aux_tel {V : Type} [Quiver V] (ε₁ ε₂ : ∀ {u v : V}, Quiver.Hom u v → ZMod 2)
    (η : V → ZMod 2) (hη : ∀ (u v : V) (e : Quiver.Hom u v), ε₂ e = ε₁ e + η u + η v)
    {u : V} : ∀ {v : V} (p : Quiver.Path u v),
      pathParity ε₂ p = pathParity ε₁ p + η u + η v := by
  intro v p
  induction p with
  | nil =>
    have h2 := CharTwo.add_self_eq_zero (η u)
    simp only [pathParity]
    linear_combination -h2
  | @cons b c p e ih =>
    simp only [pathParity]
    have h1 := hη _ _ e
    have h2 := CharTwo.add_self_eq_zero (η b)
    linear_combination ih + h1 + h2

theorem OMA.aux_comp {V : Type} [Quiver V] (ε : ∀ {u v : V}, Quiver.Hom u v → ZMod 2)
    {u v : V} (p : Quiver.Path u v) : ∀ {w : V} (q : Quiver.Path v w),
      pathParity ε (p.comp q) = pathParity ε p + pathParity ε q := by
  intro w q
  induction q with
  | nil => simp [pathParity]
  | cons q e ih => simp only [Quiver.Path.comp_cons, pathParity, ih, add_assoc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05782.main := by
  intro V _ source sink ε₁ ε₂ hyp
  constructor
  · rintro ⟨η, hη0, hηe⟩
    constructor
    · intro s t hs ht p
      have h3 := OMA.aux_tel ε₁ ε₂ η hηe p
      rw [hη0 s (Or.inl hs), hη0 t (Or.inr ht)] at h3
      simpa using h3.symm
    · intro v p
      have h3 := OMA.aux_tel ε₁ ε₂ η hηe p
      have h2 := CharTwo.add_self_eq_zero (η v)
      linear_combination -h3 - h2
  · rintro ⟨h1, -⟩
    have hA : ∀ (s v t : V), source s → sink t →
        ∀ (p : Quiver.Path s v) (q : Quiver.Path v t),
        pathParity ε₁ p + pathParity ε₂ p = pathParity ε₁ q + pathParity ε₂ q := by
      intro s v t hs ht p q
      have h := h1 s t hs ht (p.comp q)
      rw [OMA.aux_comp, OMA.aux_comp] at h
      have c1 := CharTwo.add_self_eq_zero (pathParity ε₂ p)
      have c2 := CharTwo.add_self_eq_zero (pathParity ε₁ q)
      linear_combination h + c1 - c2
    have hB : ∀ (s v : V) (p : Quiver.Path s v),
        pathParity ε₁ p + pathParity ε₂ p = 0 ∨
          ∃ t, sink t ∧ Nonempty (Quiver.Path v t) := by
      intro s v p
      cases p with
      | nil => left; simp [pathParity]
      | cons p0 e =>
        right
        obtain ⟨s₀, t, _, ht, _, hq⟩ := hyp _ _ e
        exact ⟨t, ht, hq⟩
    have huniq : ∀ (v s s' : V), source s → source s' →
        ∀ (p : Quiver.Path s v) (p' : Quiver.Path s' v),
        pathParity ε₁ p + pathParity ε₂ p = pathParity ε₁ p' + pathParity ε₂ p' := by
      intro v s s' hs hs' p p'
      rcases hB s v p with h0 | ⟨t, ht, ⟨q⟩⟩
      · rcases hB s' v p' with h0' | ⟨t, ht, ⟨q⟩⟩
        · rw [h0, h0']
        · exact (hA s v t hs ht p q).trans (hA s' v t hs' ht p' q).symm
      · exact (hA s v t hs ht p q).trans (hA s' v t hs' ht p' q).symm
    have hex : ∀ v, ∃ x : ZMod 2,
        (∀ s, source s → ∀ p : Quiver.Path s v,
          pathParity ε₁ p + pathParity ε₂ p = x) ∧
        ((¬ ∃ s, source s ∧ Nonempty (Quiver.Path s v)) → x = 0) := by
      intro v
      by_cases h : ∃ s, source s ∧ Nonempty (Quiver.Path s v)
      · obtain ⟨s, hs, ⟨p⟩⟩ := h
        exact ⟨_, fun s' hs' p' => huniq v s' s hs' hs p' p,
          fun hn => absurd ⟨s, hs, ⟨p⟩⟩ hn⟩
      · exact ⟨0, fun s hs p => absurd ⟨s, hs, ⟨p⟩⟩ h, fun _ => rfl⟩
    choose η hη hη' using hex
    refine ⟨η, ?_, ?_⟩
    · rintro v (hv | hv)
      · have h3 := hη v v hv Quiver.Path.nil
        simpa [pathParity] using h3.symm
      · by_cases h : ∃ s, source s ∧ Nonempty (Quiver.Path s v)
        · obtain ⟨s, hs, ⟨p⟩⟩ := h
          rw [← hη v s hs p, h1 s v hs hv p]
          exact CharTwo.add_self_eq_zero _
        · exact hη' v h
    · intro u v e
      obtain ⟨s, t, hs, ht, ⟨p⟩, _⟩ := hyp u v e
      have hu := hη u s hs p
      have hv := hη v s hs (p.cons e)
      simp only [pathParity] at hv
      have c1 := CharTwo.add_self_eq_zero (pathParity ε₁ p)
      have c2 := CharTwo.add_self_eq_zero (pathParity ε₂ p)
      have c3 := CharTwo.add_self_eq_zero (ε₁ e)
      linear_combination hu + hv - c1 - c2 - c3
