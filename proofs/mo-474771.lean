import OMAStatements.S_mo_474771
import Mathlib

open OMA.S_mo_474771

namespace OMA.P_mo_474771

variable {L : Type*} [Lattice L]

theorem f_top {x y : L} (f : Below x ≃o Below y) : (f ⟨x, le_rfl⟩).1 = y := by
  apply le_antisymm (f ⟨x, le_rfl⟩).2
  have : f.symm ⟨y, le_rfl⟩ ≤ ⟨x, le_rfl⟩ := (f.symm ⟨y, le_rfl⟩).2
  have h2 := f.monotone this
  rw [OrderIso.apply_symm_apply] at h2
  exact h2

theorem g_bot {x y : L} (g : Above x ≃o Above y) : (g ⟨x, le_rfl⟩).1 = y := by
  refine le_antisymm ?_ (g ⟨x, le_rfl⟩).2
  have : (⟨x, le_rfl⟩ : Above x) ≤ g.symm ⟨y, le_rfl⟩ := (g.symm ⟨y, le_rfl⟩).2
  have h2 := g.monotone this
  rw [OrderIso.apply_symm_apply] at h2
  exact h2

open Classical in
/-- The glued map. -/
noncomputable def glue (x y : L) (f : Below x ≃o Below y) (g : Above x ≃o Above y)
    (h : Across x ≃o Across y) (a : L) : L :=
  if ha : a ≤ x then (f ⟨a, ha⟩).1 else if hb : x ≤ a then (g ⟨a, hb⟩).1 else (h ⟨a, ha, hb⟩).1

theorem glue_mono (x y : L) (f : Below x ≃o Below y) (g : Above x ≃o Above y)
    (h : Across x ≃o Across y)
    (hp : ∀ z : Across x, f (lowLabel x z) = lowLabel y (h z) ∧
      g (highLabel x z) = highLabel y (h z)) : Monotone (glue x y f g h) := by
  intro a b hab
  unfold glue
  by_cases ha1 : a ≤ x
  · rw [dif_pos ha1]
    by_cases hb1 : b ≤ x
    · rw [dif_pos hb1]
      exact f.monotone (show (⟨a, ha1⟩ : Below x) ≤ ⟨b, hb1⟩ from hab)
    · rw [dif_neg hb1]
      by_cases hb2 : x ≤ b
      · rw [dif_pos hb2]
        exact (f ⟨a, ha1⟩).2.trans (g ⟨b, hb2⟩).2
      · rw [dif_neg hb2]
        have h1 := (hp ⟨b, hb1, hb2⟩).1
        have h2 : (⟨a, ha1⟩ : Below x) ≤ lowLabel x ⟨b, hb1, hb2⟩ := le_inf hab ha1
        have h3 := f.monotone h2
        rw [h1] at h3
        exact (show (f ⟨a, ha1⟩).1 ≤ (h ⟨b, hb1, hb2⟩).1 ⊓ y from h3).trans inf_le_left
  · rw [dif_neg ha1]
    by_cases ha2 : x ≤ a
    · rw [dif_pos ha2]
      by_cases hb1 : b ≤ x
      · exact absurd (hab.trans hb1) ha1
      · rw [dif_neg hb1, dif_pos (ha2.trans hab)]
        exact g.monotone (show (⟨a, ha2⟩ : Above x) ≤ ⟨b, ha2.trans hab⟩ from hab)
    · rw [dif_neg ha2]
      by_cases hb1 : b ≤ x
      · exact absurd (hab.trans hb1) ha1
      · rw [dif_neg hb1]
        by_cases hb2 : x ≤ b
        · rw [dif_pos hb2]
          have h1 := (hp ⟨a, ha1, ha2⟩).2
          have h2 : highLabel x ⟨a, ha1, ha2⟩ ≤ (⟨b, hb2⟩ : Above x) := sup_le hab hb2
          have h3 := g.monotone h2
          rw [h1] at h3
          exact le_sup_left.trans (show (h ⟨a, ha1, ha2⟩).1 ⊔ y ≤ (g ⟨b, hb2⟩).1 from h3)
        · rw [dif_neg hb2]
          exact h.monotone (show (⟨a, ha1, ha2⟩ : Across x) ≤ ⟨b, hb1, hb2⟩ from hab)

theorem glue_left (x y : L) (f : Below x ≃o Below y) (g : Above x ≃o Above y)
    (h : Across x ≃o Across y) (a : L) :
    glue y x f.symm g.symm h.symm (glue x y f g h a) = a := by
  unfold glue
  by_cases ha : a ≤ x
  · rw [dif_pos ha, dif_pos (f ⟨a, ha⟩).2]
    simp
  · rw [dif_neg ha]
    by_cases hb : x ≤ a
    · rw [dif_pos hb]
      have hn : ¬ (g ⟨a, hb⟩).1 ≤ y := by
        intro hle
        have heq : (g ⟨a, hb⟩).1 = y := le_antisymm hle (g ⟨a, hb⟩).2
        have : g ⟨a, hb⟩ = g ⟨x, le_rfl⟩ := Subtype.ext (by rw [heq, g_bot])
        have := congrArg Subtype.val (g.injective this)
        exact ha (by simp at this; rw [this])
      rw [dif_neg hn, dif_pos (g ⟨a, hb⟩).2]
      simp
    · rw [dif_neg hb, dif_neg (h ⟨a, ha, hb⟩).2.1, dif_neg (h ⟨a, ha, hb⟩).2.2]
      simp

theorem symm_profile (x y : L) (f : Below x ≃o Below y) (g : Above x ≃o Above y)
    (h : Across x ≃o Across y)
    (hp : ∀ z : Across x, f (lowLabel x z) = lowLabel y (h z) ∧
      g (highLabel x z) = highLabel y (h z)) :
    ∀ w : Across y, f.symm (lowLabel y w) = lowLabel x (h.symm w) ∧
      g.symm (highLabel y w) = highLabel x (h.symm w) := by
  intro w
  have := hp (h.symm w)
  rw [OrderIso.apply_symm_apply] at this
  constructor
  · rw [← this.1]; simp
  · rw [← this.2]; simp

end OMA.P_mo_474771

open OMA.P_mo_474771 in
theorem OMA.solution : type_of% @OMA.S_mo_474771.main := by
  intro L _ _
  constructor
  · intro hE x y f g
    obtain ⟨H, hf, hg⟩ := hE x y f g
    have hx : H x = y := by rw [hf ⟨x, le_rfl⟩, f_top]
    have hy : H.symm y = x := by rw [← hx, OrderIso.symm_apply_apply]
    let h : Across x ≃o Across y :=
      { toFun := fun z => ⟨H z.1, fun hle => z.2.1 (by rw [← hx] at hle; exact H.le_iff_le.mp hle),
          fun hle => z.2.2 (by rw [← hx] at hle; exact H.le_iff_le.mp hle)⟩
        invFun := fun w => ⟨H.symm w.1,
          fun hle => w.2.1 (by rw [← hy] at hle; exact H.symm.le_iff_le.mp hle),
          fun hle => w.2.2 (by rw [← hy] at hle; exact H.symm.le_iff_le.mp hle)⟩
        left_inv := fun z => Subtype.ext (by simp)
        right_inv := fun w => Subtype.ext (by simp)
        map_rel_iff' := by
          intro a b
          show H a.1 ≤ H b.1 ↔ a.1 ≤ b.1
          exact H.le_iff_le }
    refine ⟨h, fun z => ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
    · show (f (lowLabel x z)).1 = H z.1 ⊓ y
      rw [← hf (lowLabel x z)]
      show H (z.1 ⊓ x) = H z.1 ⊓ y
      rw [map_inf, hx]
    · show (g (highLabel x z)).1 = H z.1 ⊔ y
      rw [← hg (highLabel x z)]
      show H (z.1 ⊔ x) = H z.1 ⊔ y
      rw [map_sup, hx]
  · intro hP x y f g
    obtain ⟨h, hp⟩ := hP x y f g
    have hp' := symm_profile x y f g h hp
    let e : L ≃ L :=
      { toFun := glue x y f g h
        invFun := glue y x f.symm g.symm h.symm
        left_inv := glue_left x y f g h
        right_inv := fun b => by
          have := glue_left y x f.symm g.symm h.symm b
          simpa using this }
    refine ⟨e.toOrderIso (glue_mono x y f g h hp) (glue_mono y x f.symm g.symm h.symm hp'),
      fun a => ?_, fun b => ?_⟩
    · show glue x y f g h a.1 = _
      unfold glue
      rw [dif_pos a.2]
    · show glue x y f g h b.1 = _
      unfold glue
      by_cases hb : b.1 ≤ x
      · have hbx : b.1 = x := le_antisymm hb b.2
        rw [dif_pos hb]
        have e1 : (⟨b.1, hb⟩ : Below x) = ⟨x, le_rfl⟩ := Subtype.ext hbx
        have e2 : b = ⟨x, le_rfl⟩ := Subtype.ext hbx
        rw [e1, e2, f_top, g_bot]
      · rw [dif_neg hb, dif_pos b.2]
