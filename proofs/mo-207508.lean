import OMAStatements.S_mo_207508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207508.main := by
  let F : OMA.S_mo_207508.Endofunctor :=
    { obj := fun X => {t : X × X × X // t.1 = t.2.1 ∨ t.2.1 = t.2.2 ∨ t.2.2 = t.1}
      map := fun f x =>
        ⟨(f x.1.1, f x.1.2.1, f x.1.2.2), by
          rcases x.2 with h | h | h
          · exact Or.inl (congrArg f h)
          · exact Or.inr (Or.inl (congrArg f h))
          · exact Or.inr (Or.inr (congrArg f h))⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ _ => rfl }
  refine ⟨F, ?_, ?_, Bool × Bool, Bool, Bool, Unit, Prod.fst, Prod.snd,
    fun _ => (), fun _ => (), ?_, ?_, ?_, ?_⟩
  · intro X Y f hf
    let e := Equiv.ofBijective f hf
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h := congrArg (F.map e.symm) hxy
      rw [← F.map_comp, ← F.map_comp] at h
      have hid : e.symm ∘ f = id := by
        funext z
        exact e.symm_apply_apply z
      rw [hid, F.map_id, F.map_id] at h
      exact h
    · intro y
      refine ⟨F.map e.symm y, ?_⟩
      rw [← F.map_comp]
      have hid : f ∘ e.symm = id := by
        funext z
        exact e.apply_symm_apply z
      rw [hid, F.map_id]
  · intro X Y f hf ⟨⟨y1, y2, y3⟩, hy⟩
    dsimp only at hy
    rcases hy with h | h | h
    · obtain ⟨x1, hx1⟩ := hf y1
      obtain ⟨x3, hx3⟩ := hf y3
      refine ⟨⟨(x1, x1, x3), Or.inl rfl⟩, ?_⟩
      apply Subtype.ext
      simp [F, hx1, hx3, h]
    · obtain ⟨x1, hx1⟩ := hf y1
      obtain ⟨x2, hx2⟩ := hf y2
      refine ⟨⟨(x1, x2, x2), Or.inr (Or.inl rfl)⟩, ?_⟩
      apply Subtype.ext
      simp [F, hx1, hx2, h]
    · obtain ⟨x1, hx1⟩ := hf y1
      obtain ⟨x2, hx2⟩ := hf y2
      refine ⟨⟨(x1, x2, x1), Or.inr (Or.inr rfl)⟩, ?_⟩
      apply Subtype.ext
      simp [F, hx1, hx2, h]
  · refine ⟨fun _ => rfl, fun x y _ => ⟨(x, y), ⟨rfl, rfl⟩, ?_⟩⟩
    rintro ⟨x', y'⟩ ⟨rfl, rfl⟩
    rfl
  · intro hcart
    let u : F.obj Bool := ⟨(false, false, true), Or.inl rfl⟩
    let v : F.obj Bool := ⟨(false, true, true), Or.inr (Or.inl rfl)⟩
    obtain ⟨⟨⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩, hp⟩, ⟨ha, hb⟩, _⟩ := hcart.2 u v rfl
    have ha' := congrArg Subtype.val ha
    have hb' := congrArg Subtype.val hb
    simp [F, u, v] at ha' hb'
    rcases ha' with ⟨rfl, rfl, rfl⟩
    rcases hb' with ⟨rfl, rfl, rfl⟩
    simp at hp
  · exact ⟨fun _ => rfl, fun _ => ⟨true, rfl⟩, fun x y _ => ⟨(x, y), rfl, rfl⟩⟩
  · intro hreedy
    let u : F.obj Bool := ⟨(false, false, true), Or.inl rfl⟩
    let v : F.obj Bool := ⟨(false, true, true), Or.inr (Or.inl rfl)⟩
    obtain ⟨⟨⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩, hp⟩, ha, hb⟩ := hreedy.2.2 u v rfl
    have ha' := congrArg Subtype.val ha
    have hb' := congrArg Subtype.val hb
    simp [F, u, v] at ha' hb'
    rcases ha' with ⟨rfl, rfl, rfl⟩
    rcases hb' with ⟨rfl, rfl, rfl⟩
    simp at hp
