import OMAStatements.S_mo_85628
open OMA.S_mo_85628
open CategoryTheory
namespace OMAAux_S_mo_85628
open CategoryTheory
theorem main_aux : ¬ (∀ (C D : Type) [SmallCategory C] [SmallCategory D] (L : C ⥤ D) (R : D ⥤ C)
    (adj : L ⊣ R), L.Faithful → R.IsLeftAdjoint →
    ∀ d : D, Epi (adj.counit.app d) → L.essImage d) := by
  intro h
  have gc1 : GaloisConnection (fun _ : PUnit => (0 : Fin 2)) (fun _ : Fin 2 => PUnit.unit) :=
    fun _ d => ⟨fun _ => le_rfl, fun _ => Fin.zero_le d⟩
  have gc2 : GaloisConnection (fun _ : Fin 2 => PUnit.unit) (fun _ : PUnit => (1 : Fin 2)) :=
    fun d _ => ⟨fun _ => Fin.le_last d, fun _ => le_rfl⟩
  have hfaith : gc1.monotone_l.functor.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hR : gc1.monotone_u.functor.IsLeftAdjoint := gc2.adjunction.isLeftAdjoint
  have := h PUnit (Fin 2) gc1.monotone_l.functor gc1.monotone_u.functor gc1.adjunction hfaith hR
    (1 : Fin 2) ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨c, ⟨i⟩⟩ := this
  have h1 : (1 : Fin 2) ≤ (0 : Fin 2) := leOfHom i.inv
  exact absurd h1 (by decide)
end OMAAux_S_mo_85628

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85628.main) := by exact @OMAAux_S_mo_85628.main_aux
