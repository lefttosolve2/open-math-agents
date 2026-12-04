import OMAStatements.S_mo_401843
import Mathlib
namespace OMA.X_mo_401843

theorem aux : True := trivial

end OMA.X_mo_401843

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_401843.main := by
  intro C _ _ D _ _ P _ Q _ _ S _
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q P.isoModSerre r
    refine ⟨φ.X', φ.s, φ.f, φ.hs, ?_⟩
    rw [← ObjectProperty.SerreClassLocalization.map_eq_zero_iff Q P, Q.map_sub, Q.map_comp,
      sub_eq_zero]
    have h1 := φ.map_s_comp_map Q (Localization.inverts Q _)
    calc Q.map φ.f ≫ Q.map S.g = Q.map φ.s ≫ (φ.map Q (Localization.inverts Q _) ≫ Q.map S.g) := by
          rw [← Category.assoc, h1]
      _ = Q.map φ.s := by rw [← hφ, hr, Category.comp_id]
  · rintro ⟨X', s, f, hs, himg⟩
    have h0 := (ObjectProperty.SerreClassLocalization.map_eq_zero_iff Q P (f ≫ S.g - s)).mpr himg
    rw [Q.map_sub, Q.map_comp, sub_eq_zero] at h0
    have : IsIso (Q.map s) := Localization.inverts Q P.isoModSerre s hs
    exact ⟨inv (Q.map s) ≫ Q.map f, by rw [Category.assoc, h0, IsIso.inv_hom_id]⟩
