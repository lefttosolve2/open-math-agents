import OMAStatements.S_mo_401843

open CategoryTheory CategoryTheory.Limits ObjectProperty.SerreClassLocalization

theorem OMA.solution : type_of% @OMA.S_mo_401843.main := by
  intro C _ _ D _ _ P _ Q _ _ S _
  have eq_iff {X Y : C} (f g : X ⟶ Y) :
      Q.map f = Q.map g ↔ P (Abelian.image (f - g)) := by
    rw [← map_eq_zero_iff Q P, Q.map_sub, sub_eq_zero]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction Q P.isoModSerre r
    have h : Q.map ψ.s ≫ r = Q.map ψ.f := by
      rw [hψ, MorphismProperty.RightFraction.map_s_comp_map]
    refine ⟨_, ψ.s, ψ.f, ψ.hs, (eq_iff _ _).1 ?_⟩
    rw [Q.map_comp, ← h, Category.assoc, hr, Category.comp_id]
  · rintro ⟨X', s, f, hs, hf⟩
    have := Localization.inverts Q P.isoModSerre s hs
    refine ⟨inv (Q.map s) ≫ Q.map f, ?_⟩
    rw [Category.assoc, ← Q.map_comp, (eq_iff _ _).2 hf, IsIso.inv_hom_id]
