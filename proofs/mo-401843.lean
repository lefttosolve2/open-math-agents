import OMAStatements.S_mo_401843
import Mathlib
open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_401843.main := by
  intro C _ _ D _ _ P _ Q _ _ S _
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction Q P.isoModSerre r
    have hfac : Q.map ψ.s ≫ r = Q.map ψ.f := by
      rw [hψ, MorphismProperty.RightFraction.map_s_comp_map]
    refine ⟨ψ.X', ψ.s, ψ.f, ψ.hs, ?_⟩
    rw [← ObjectProperty.SerreClassLocalization.map_eq_zero_iff Q P, Q.map_sub, Q.map_comp,
      ← hfac, Category.assoc, hr, Category.comp_id, sub_self]
  · rintro ⟨X', s, f, hs, hP⟩
    haveI : IsIso (Q.map s) := Localization.inverts Q P.isoModSerre s hs
    have h0 := (ObjectProperty.SerreClassLocalization.map_eq_zero_iff Q P (f ≫ S.g - s)).2 hP
    rw [Q.map_sub, Q.map_comp, sub_eq_zero] at h0
    refine ⟨inv (Q.map s) ≫ Q.map f, ?_⟩
    rw [Category.assoc, h0, IsIso.inv_hom_id]
