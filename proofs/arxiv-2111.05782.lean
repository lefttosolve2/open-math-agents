import OMAStatements.S_arxiv_2111_05782

namespace OMAAux2111

open OMA.S_arxiv_2111_05782

theorem two (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

theorem pp_comp {V : Type} [Quiver V] (ε : ∀ {u v : V}, Quiver.Hom u v → ZMod 2)
    {a b c : V} (p : Quiver.Path a b) (q : Quiver.Path b c) :
    pathParity ε (p.comp q) = pathParity ε p + pathParity ε q := by
  induction q with
  | nil => simp [pathParity]
  | cons q e ih => rw [Quiver.Path.comp_cons]; simp only [pathParity, ih]; ring

theorem pp_gauge {V : Type} [Quiver V] (ε₁ ε₂ : ∀ {u v : V}, Quiver.Hom u v → ZMod 2)
    (η : V → ZMod 2) (h : ∀ (u v : V) (e : Quiver.Hom u v), ε₂ e = ε₁ e + η u + η v)
    {a b : V} (p : Quiver.Path a b) :
    pathParity ε₂ p = pathParity ε₁ p + η a + η b := by
  induction p with
  | nil => simp only [pathParity]; linear_combination -(two (η a))
  | @cons c d p e ih =>
    simp only [pathParity, ih, h _ _ e]
    linear_combination two (η c)

end OMAAux2111

open OMA.S_arxiv_2111_05782 OMAAux2111 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05782.main := by
  intro V _ source sink ε₁ ε₂ hedge
  constructor
  · rintro ⟨η, h0, h⟩
    refine ⟨fun s t hs ht p => ?_, fun v p => ?_⟩
    · rw [pp_gauge ε₁ ε₂ η h p, h0 s (Or.inl hs), h0 t (Or.inr ht)]; ring
    · rw [pp_gauge ε₁ ε₂ η h p, add_assoc, two]; ring
  · rintro ⟨hst, -⟩
    classical
    let D : ∀ {a b : V}, Quiver.Path a b → ZMod 2 :=
      fun p => pathParity ε₁ p + pathParity ε₂ p
    have Dcomp : ∀ {a b c : V} (p : Quiver.Path a b) (q : Quiver.Path b c),
        D (p.comp q) = D p + D q := by
      intro a b c p q; simp only [D, pp_comp]; ring
    have D0 : ∀ {s t : V}, source s → sink t → ∀ p : Quiver.Path s t, D p = 0 := by
      intro s t hs ht p
      show pathParity ε₁ p + pathParity ε₂ p = 0
      rw [hst s t hs ht p]; exact two _
    have F : ∀ {s s' v t : V}, source s → source s' → sink t →
        ∀ (p : Quiver.Path s v) (p' : Quiver.Path s' v) (q : Quiver.Path v t), D p = D p' := by
      intro s s' v t hs hs' ht p p' q
      have h1 := D0 hs ht (p.comp q)
      have h2 := D0 hs' ht (p'.comp q)
      rw [Dcomp] at h1 h2
      linear_combination h1 - h2
    let η : V → ZMod 2 := fun v =>
      if h : ∃ s, source s ∧ Nonempty (Quiver.Path s v) then D h.choose_spec.2.some else 0
    have hη : ∀ {s v t : V}, source s → sink t → ∀ (p : Quiver.Path s v),
        Quiver.Path v t → η v = D p := by
      intro s v t hs ht p q
      have h : ∃ s, source s ∧ Nonempty (Quiver.Path s v) := ⟨s, hs, ⟨p⟩⟩
      simp only [η, dif_pos h]
      exact F h.choose_spec.1 hs ht _ p q
    have key : ∀ {s' w : V} (p : Quiver.Path s' w),
        D p = 0 ∨ ∃ x : V, Nonempty (Quiver.Hom x w) := by
      intro s' w p
      cases p with
      | nil => left; simp [D, pathParity]
      | cons p' e => right; exact ⟨_, ⟨e⟩⟩
    refine ⟨η, fun v hv => ?_, fun u v e => ?_⟩
    · by_cases h : ∃ s, source s ∧ Nonempty (Quiver.Path s v)
      · simp only [η, dif_pos h]
        rcases hv with hsrc | hsnk
        · rcases key h.choose_spec.2.some with h0 | ⟨x, ⟨e⟩⟩
          · exact h0
          · obtain ⟨s1, t1, hs1, ht1, ⟨a⟩, ⟨b⟩⟩ := hedge x v e
            rw [F h.choose_spec.1 hsrc ht1 h.choose_spec.2.some Quiver.Path.nil b]
            simp [D, pathParity]
        · exact D0 h.choose_spec.1 hsnk _
      · simp only [η, dif_neg h]
    · obtain ⟨s, t, hs, ht, ⟨a⟩, ⟨b⟩⟩ := hedge u v e
      have hu : η u = D a := hη hs ht a ((Quiver.Path.nil.cons e).comp b)
      have hv : η v = D (a.cons e) := hη hs ht (a.cons e) b
      have hD : D (a.cons e) = D a + ε₁ e + ε₂ e := by simp only [D, pathParity]; ring
      rw [hu, hv, hD]
      linear_combination -(two (D a)) - two (ε₁ e)
