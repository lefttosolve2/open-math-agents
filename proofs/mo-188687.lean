import OMAStatements.S_mo_188687

namespace OMA.P_mo_188687

open OMA.S_mo_188687 CategoryTheory

theorem solution : type_of% @OMA.S_mo_188687.main := by
  intro A B C D _ _ _ _ Gₗ G Fₗ F K H adjG adjF _ _ _ _ θ b
  have hiso_unit : IsIso (adjG.unit.app b) := by
    let inv : G.obj (Gₗ.obj b) ⟶ b := Gₗ.preimage (adjG.counit.app (Gₗ.obj b))
    have hinv_map : Gₗ.map inv = adjG.counit.app (Gₗ.obj b) := Gₗ.map_preimage _
    have h1 : adjG.unit.app b ≫ inv = 𝟙 b := by
      apply Gₗ.map_injective
      have htri := adjG.left_triangle_components b
      simp [Functor.map_comp, hinv_map, htri]
    have h2 : inv ≫ adjG.unit.app b = 𝟙 (G.obj (Gₗ.obj b)) := by
      apply (adjG.homEquiv (G.obj (Gₗ.obj b)) (Gₗ.obj b)).symm.injective
      have htri := adjG.left_triangle_components b
      simp [Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc,
        htri, hinv_map]
    exact ⟨inv, h1, h2⟩
  have hiso_counit : IsIso (adjF.counit.app (K.obj (Gₗ.obj b))) := by
    let c := K.obj (Gₗ.obj b)
    let inv : c ⟶ Fₗ.obj (F.obj c) := F.preimage (adjF.unit.app (F.obj c))
    have hinv_map : F.map inv = adjF.unit.app (F.obj c) := F.map_preimage _
    have h1 : inv ≫ adjF.counit.app c = 𝟙 c := by
      apply F.map_injective
      have htri := adjF.right_triangle_components c
      simp [Functor.map_comp, hinv_map, htri]
    have h2 : adjF.counit.app c ≫ inv = 𝟙 (Fₗ.obj (F.obj c)) := by
      apply (adjF.homEquiv (F.obj c) (Fₗ.obj (F.obj c))).injective
      have htri := adjF.right_triangle_components c
      simp [Adjunction.homEquiv_apply, Functor.map_comp, ← Category.assoc,
        htri, hinv_map]
    exact ⟨inv, h2, h1⟩
  let _ : IsIso (adjG.unit.app b) := hiso_unit
  let _ : IsIso (adjF.counit.app (K.obj (Gₗ.obj b))) := hiso_counit
  infer_instance

end OMA.P_mo_188687

theorem OMA.solution : type_of% @OMA.S_mo_188687.main :=
  OMA.P_mo_188687.solution
