import OMAStatements.S_mo_97562
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_97562.main := by
  intro C J _ _ c F hl
  have hid : c.π.app c.pt = 𝟙 c.pt := by
    apply hl.hom_ext
    intro j
    have := c.w (c.π.app (F.obj j))
    simp only [Functor.id_map] at this
    simpa using this
  refine ⟨IsInitial.ofUniqueHom (fun Y => c.π.app Y) (fun Y m => ?_)⟩
  have := c.w m
  simp only [Functor.id_map, hid, Category.id_comp] at this
  exact this
