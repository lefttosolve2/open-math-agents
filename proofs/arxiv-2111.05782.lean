import OMAStatements.S_arxiv_2111_05782
import Mathlib

theorem OMA.S_arxiv_2111_05782_comp {V : Type} [Quiver V]
    (ε : ∀ {u v : V}, Quiver.Hom u v → ZMod 2) {a b : V} (p : Quiver.Path a b) :
    ∀ {c : V} (q : Quiver.Path b c), OMA.S_arxiv_2111_05782.pathParity ε (p.comp q) =
      OMA.S_arxiv_2111_05782.pathParity ε p + OMA.S_arxiv_2111_05782.pathParity ε q := by
  intro c q
  induction q with
  | nil => simp [OMA.S_arxiv_2111_05782.pathParity]
  | cons q e ih =>
    rw [Quiver.Path.comp_cons]
    simp only [OMA.S_arxiv_2111_05782.pathParity]
    rw [ih]
    ring

theorem OMA.S_arxiv_2111_05782_tele {V : Type} [Quiver V]
    (ε₁ ε₂ : ∀ {u v : V}, Quiver.Hom u v → ZMod 2) (η : V → ZMod 2)
    (hη : ∀ (u v : V) (e : Quiver.Hom u v), ε₂ e = ε₁ e + η u + η v) {a : V} :
    ∀ {b : V} (p : Quiver.Path a b), OMA.S_arxiv_2111_05782.pathParity ε₂ p =
      OMA.S_arxiv_2111_05782.pathParity ε₁ p + η a + η b := by
  have hz : (2 : ZMod 2) = 0 := rfl
  intro b p
  induction p with
  | nil =>
    simp only [OMA.S_arxiv_2111_05782.pathParity]
    linear_combination (-η a) * hz
  | cons p e ih =>
    rename_i w v
    simp only [OMA.S_arxiv_2111_05782.pathParity]
    rw [ih, hη]
    linear_combination η w * hz

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05782.main := by
  intro V _ source sink ε₁ ε₂ hcov
  have hz : (2 : ZMod 2) = 0 := rfl
  constructor
  · rintro ⟨η, hη0, hη⟩
    refine ⟨fun s t hs ht p => ?_, fun v p => ?_⟩
    · rw [OMA.S_arxiv_2111_05782_tele ε₁ ε₂ η hη p, hη0 s (Or.inl hs), hη0 t (Or.inr ht)]
      ring
    · rw [OMA.S_arxiv_2111_05782_tele ε₁ ε₂ η hη p]
      linear_combination (-η v) * hz
  · rintro ⟨hst, -⟩
    have K : ∀ {s w t : V}, source s → sink t → ∀ (p : Quiver.Path s w) (q : Quiver.Path w t),
        OMA.S_arxiv_2111_05782.pathParity ε₁ p + OMA.S_arxiv_2111_05782.pathParity ε₂ p =
        OMA.S_arxiv_2111_05782.pathParity ε₁ q + OMA.S_arxiv_2111_05782.pathParity ε₂ q := by
      intro s w t hs ht p q
      have hc := hst s t hs ht (p.comp q)
      rw [OMA.S_arxiv_2111_05782_comp, OMA.S_arxiv_2111_05782_comp] at hc
      linear_combination hc + (OMA.S_arxiv_2111_05782.pathParity ε₂ p -
        OMA.S_arxiv_2111_05782.pathParity ε₁ q) * hz
    classical
    let η : V → ZMod 2 := fun w =>
      if source w ∨ sink w then 0 else
        if h : ∃ t, sink t ∧ Nonempty (Quiver.Path w t) then
          OMA.S_arxiv_2111_05782.pathParity ε₁ (Classical.choice h.choose_spec.2) +
            OMA.S_arxiv_2111_05782.pathParity ε₂ (Classical.choice h.choose_spec.2)
        else 0
    have hnil1 : ∀ w : V, OMA.S_arxiv_2111_05782.pathParity ε₁ (Quiver.Path.nil : Quiver.Path w w) = 0 :=
      fun w => rfl
    have hnil2 : ∀ w : V, OMA.S_arxiv_2111_05782.pathParity ε₂ (Quiver.Path.nil : Quiver.Path w w) = 0 :=
      fun w => rfl
    have Eta : ∀ {s w : V}, source s → ∀ p : Quiver.Path s w,
        (∃ t, sink t ∧ Nonempty (Quiver.Path w t)) →
        η w = OMA.S_arxiv_2111_05782.pathParity ε₁ p + OMA.S_arxiv_2111_05782.pathParity ε₂ p := by
      intro s w hs p hq
      simp only [η]
      by_cases hss : source w ∨ sink w
      · rw [if_pos hss]
        rcases hss with hw | hw
        · obtain ⟨t, ht, ⟨q⟩⟩ := hq
          have h1 := K hs ht p q
          have h2 := K hw ht Quiver.Path.nil q
          rw [hnil1, hnil2] at h2
          rw [h1, ← h2]; ring
        · have h1 := K hs hw p Quiver.Path.nil
          rw [hnil1, hnil2] at h1
          rw [h1]; ring
      · rw [if_neg hss, dif_pos hq]
        exact (K hs hq.choose_spec.1 p _).symm
    refine ⟨η, fun v hv => ?_, fun u v e => ?_⟩
    · simp only [η, if_pos hv]
    · obtain ⟨s, t, hs, ht, ⟨p⟩, ⟨q⟩⟩ := hcov u v e
      have hu := Eta hs p ⟨t, ht, ⟨e.toPath.comp q⟩⟩
      have hv := Eta hs (p.cons e) ⟨t, ht, ⟨q⟩⟩
      simp only [OMA.S_arxiv_2111_05782.pathParity] at hv
      rw [hu, hv]
      linear_combination (-(OMA.S_arxiv_2111_05782.pathParity ε₁ p +
        OMA.S_arxiv_2111_05782.pathParity ε₂ p) - ε₁ e) * hz
