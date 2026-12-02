import OMAStatements.S_mo_474771
import Mathlib

open OMA.S_mo_474771

theorem OMA.restrict_aux_474771 {L : Type*} [Lattice L] (x y : L)
    (f : Below x ≃o Below y) (g : Above x ≃o Above y) (h : L ≃o L)
    (h1 : ∀ a : Below x, h a.1 = (f a).1) (h2 : ∀ b : Above x, h b.1 = (g b).1) :
    ∃ k : Across x ≃o Across y, ∀ z : Across x,
      f (lowLabel x z) = lowLabel y (k z) ∧ g (highLabel x z) = highLabel y (k z) := by
  have hx : h x = y :=
    le_antisymm ((h1 ⟨x, le_rfl⟩ : h x = _).trans_le (f ⟨x, le_rfl⟩).2)
      ((g ⟨x, le_rfl⟩).2.trans_eq (h2 ⟨x, le_rfl⟩ : h x = _).symm)
  subst hx
  refine ⟨{ toFun := fun z => ⟨h z.1, fun c => z.2.1 (h.le_iff_le.1 c),
              fun c => z.2.2 (h.le_iff_le.1 c)⟩
            invFun := fun w => ⟨h.symm w.1, fun c => w.2.1 (h.symm_apply_le.1 c),
              fun c => w.2.2 (h.le_symm_apply.1 c)⟩
            left_inv := fun z => Subtype.ext (h.symm_apply_apply z.1)
            right_inv := fun w => Subtype.ext (h.apply_symm_apply w.1)
            map_rel_iff' := fun {a b} => h.le_iff_le (x := a.1) (y := b.1) }, ?_⟩
  intro z
  constructor
  · apply Subtype.ext
    exact (h1 _).symm.trans (h.map_inf z.1 x)
  · apply Subtype.ext
    exact (h2 _).symm.trans (h.map_sup z.1 x)

theorem OMA.glue_aux_474771 {L : Type*} [Lattice L] (x y : L)
    (f : Below x ≃o Below y) (g : Above x ≃o Above y) (k : Across x ≃o Across y)
    (hk : ∀ z : Across x,
      f (lowLabel x z) = lowLabel y (k z) ∧ g (highLabel x z) = highLabel y (k z)) :
    ∃ h : L ≃o L, (∀ a : Below x, h a.1 = (f a).1) ∧ (∀ b : Above x, h b.1 = (g b).1) := by
  classical
  have hfx : ∀ h : x ≤ x, (f ⟨x, h⟩).1 = y := by
    intro h
    apply le_antisymm (f ⟨x, h⟩).2
    have h0 : f.symm ⟨y, le_rfl⟩ ≤ ⟨x, h⟩ := (f.symm ⟨y, le_rfl⟩).2
    have h2 := f.monotone h0
    rw [f.apply_symm_apply] at h2
    exact h2
  have hgx : ∀ h : x ≤ x, (g ⟨x, h⟩).1 = y := by
    intro h
    refine le_antisymm ?_ (g ⟨x, h⟩).2
    have h0 : (⟨x, h⟩ : Above x) ≤ g.symm ⟨y, le_rfl⟩ := (g.symm ⟨y, le_rfl⟩).2
    have h2 := g.monotone h0
    rw [g.apply_symm_apply] at h2
    exact h2
  obtain ⟨F, hF1, hF2, hF3⟩ : ∃ F : L → L, (∀ z (h : z ≤ x), F z = (f ⟨z, h⟩).1) ∧
      (∀ z (h : x ≤ z), F z = (g ⟨z, h⟩).1) ∧
      (∀ z (h : ¬z ≤ x ∧ ¬x ≤ z), F z = (k ⟨z, h⟩).1) := by
    refine ⟨fun z => if h1 : z ≤ x then (f ⟨z, h1⟩).1 else
      if h2 : x ≤ z then (g ⟨z, h2⟩).1 else (k ⟨z, h1, h2⟩).1, ?_, ?_, ?_⟩
    · intro z h
      exact dif_pos h
    · intro z h
      by_cases h1 : z ≤ x
      · have e : z = x := le_antisymm h1 h
        subst e
        show (if h1 : z ≤ z then (f ⟨z, h1⟩).1 else _) = _
        rw [dif_pos h1, hfx, hgx]
      · show (if h1 : z ≤ x then (f ⟨z, h1⟩).1 else _) = _
        rw [dif_neg h1, dif_pos h]
    · intro z h
      show (if h1 : z ≤ x then (f ⟨z, h1⟩).1 else _) = _
      rw [dif_neg h.1, dif_neg h.2]
  have key : ∀ a b, F a ≤ F b ↔ a ≤ b := by
    intro a b
    by_cases ha : a ≤ x
    · rw [hF1 a ha]
      by_cases hb : b ≤ x
      · rw [hF1 b hb]
        exact f.le_iff_le (x := ⟨a, ha⟩) (y := ⟨b, hb⟩)
      · by_cases hb2 : x ≤ b
        · rw [hF2 b hb2]
          exact ⟨fun _ => ha.trans hb2, fun _ => (f ⟨a, ha⟩).2.trans (g ⟨b, hb2⟩).2⟩
        · rw [hF3 b ⟨hb, hb2⟩]
          have h1 := (hk ⟨b, hb, hb2⟩).1
          have h3 : (f ⟨a, ha⟩).1 ≤ (f (lowLabel x ⟨b, hb, hb2⟩)).1 ↔ a ≤ b ⊓ x :=
            f.le_iff_le (x := ⟨a, ha⟩) (y := lowLabel x ⟨b, hb, hb2⟩)
          rw [h1] at h3
          have h4 : (f ⟨a, ha⟩).1 ≤ (k ⟨b, hb, hb2⟩).1 ⊓ y ↔ a ≤ b ⊓ x := h3
          rw [le_inf_iff, le_inf_iff] at h4
          exact ⟨fun h => (h4.1 ⟨h, (f ⟨a, ha⟩).2⟩).1, fun h => (h4.2 ⟨h, ha⟩).1⟩
    · by_cases ha2 : x ≤ a
      · rw [hF2 a ha2]
        by_cases hb : b ≤ x
        · rw [hF1 b hb]
          constructor
          · intro h
            exfalso
            have h5 : (g ⟨a, ha2⟩).1 ≤ y := h.trans (f ⟨b, hb⟩).2
            have h6 : g ⟨a, ha2⟩ ≤ g ⟨x, le_rfl⟩ := by
              show (g ⟨a, ha2⟩).1 ≤ (g ⟨x, le_rfl⟩).1
              rw [hgx]
              exact h5
            exact ha (g.le_iff_le.1 h6)
          · intro h
            exact absurd (h.trans hb) ha
        · by_cases hb2 : x ≤ b
          · rw [hF2 b hb2]
            exact g.le_iff_le (x := ⟨a, ha2⟩) (y := ⟨b, hb2⟩)
          · rw [hF3 b ⟨hb, hb2⟩]
            exact ⟨fun h => absurd ((g ⟨a, ha2⟩).2.trans h) (k ⟨b, hb, hb2⟩).2.2,
              fun h => absurd (ha2.trans h) hb2⟩
      · rw [hF3 a ⟨ha, ha2⟩]
        by_cases hb : b ≤ x
        · rw [hF1 b hb]
          exact ⟨fun h => absurd (h.trans (f ⟨b, hb⟩).2) (k ⟨a, ha, ha2⟩).2.1,
            fun h => absurd (h.trans hb) ha⟩
        · by_cases hb2 : x ≤ b
          · rw [hF2 b hb2]
            have h1 := (hk ⟨a, ha, ha2⟩).2
            have h3 : (g (highLabel x ⟨a, ha, ha2⟩)).1 ≤ (g ⟨b, hb2⟩).1 ↔ a ⊔ x ≤ b :=
              g.le_iff_le (x := highLabel x ⟨a, ha, ha2⟩) (y := ⟨b, hb2⟩)
            rw [h1] at h3
            have h4 : (k ⟨a, ha, ha2⟩).1 ⊔ y ≤ (g ⟨b, hb2⟩).1 ↔ a ⊔ x ≤ b := h3
            rw [sup_le_iff, sup_le_iff] at h4
            exact ⟨fun h => (h4.1 ⟨h, (g ⟨b, hb2⟩).2⟩).1, fun h => (h4.2 ⟨h, hb2⟩).1⟩
          · rw [hF3 b ⟨hb, hb2⟩]
            exact k.le_iff_le (x := ⟨a, ha, ha2⟩) (y := ⟨b, hb, hb2⟩)
  have surj : Function.Surjective F := by
    intro w
    by_cases hw : w ≤ y
    · refine ⟨(f.symm ⟨w, hw⟩).1, ?_⟩
      rw [hF1 _ (f.symm ⟨w, hw⟩).2]
      show (f (f.symm ⟨w, hw⟩)).1 = w
      rw [f.apply_symm_apply]
    · by_cases hw2 : y ≤ w
      · refine ⟨(g.symm ⟨w, hw2⟩).1, ?_⟩
        rw [hF2 _ (g.symm ⟨w, hw2⟩).2]
        show (g (g.symm ⟨w, hw2⟩)).1 = w
        rw [g.apply_symm_apply]
      · refine ⟨(k.symm ⟨w, hw, hw2⟩).1, ?_⟩
        rw [hF3 _ (k.symm ⟨w, hw, hw2⟩).2]
        show (k (k.symm ⟨w, hw, hw2⟩)).1 = w
        rw [k.apply_symm_apply]
  exact ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff F key) surj,
    fun a => hF1 a.1 a.2, fun b => hF2 b.1 b.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_474771.main := by
  intro L _ _
  constructor
  · intro H x y f g
    obtain ⟨h, h1, h2⟩ := H x y f g
    exact OMA.restrict_aux_474771 x y f g h h1 h2
  · intro H x y f g
    obtain ⟨k, hk⟩ := H x y f g
    exact OMA.glue_aux_474771 x y f g k hk
