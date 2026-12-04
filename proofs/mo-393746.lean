import OMAStatements.S_mo_393746

namespace OMA.P_mo_393746

open OMA.S_mo_393746 CategoryTheory

universe u

theorem solution : type_of% @OMA.S_mo_393746.main.{u} := by
  intro J R _ _ _ M N h _ _ hcont hsurj hcomp y hy
  -- Build the diagram F : J ⥤ TopCat of compact Hausdorff nonempty fibers {x : M.obj j | h.app j x = y j}!
  let Fiber : J → Type u := fun j => {x : M.obj j // h.app j x = y j}
  have hmap_mem : ∀ {j k : J} (f : j ⟶ k) (x : Fiber j), h.app k (M.map f x.1) = y k := by
    intro j k f x
    have hnat : (M.map f ≫ h.app k) x.1 = (h.app j ≫ N.map f) x.1 := by
      rw [h.naturality f]
    change (M.map f ≫ h.app k) x.1 = y k
    rw [hnat]
    change N.map f (h.app j x.1) = y k
    rw [x.2, hy f]
  let F : J ⥤ TopCat.{u} :=
    { obj := fun j => TopCat.of (Fiber j)
      map := fun {j k} f =>
        TopCat.ofHom ⟨fun x => ⟨M.map f x.1, hmap_mem f x⟩,
          Continuous.subtype_mk ((hcont f).comp continuous_subtype_val) _⟩
      map_id := fun j => by
        ext x
        change M.map (𝟙 j) x.1 = x.1
        rw [M.map_id]
        rfl
      map_comp := fun f g => by
        ext x
        change M.map (f ≫ g) x.1 = M.map g (M.map f x.1)
        rw [M.map_comp]
        rfl }
  have hne : ∀ j : J, Nonempty (F.obj j) := fun j => by
    obtain ⟨x, hx⟩ := hsurj j (y j)
    exact ⟨⟨x, hx⟩⟩
  have hcompact : ∀ j : J, CompactSpace (F.obj j) := fun j =>
    isCompact_iff_compactSpace.mp (hcomp j (y j))
  have ht2 : ∀ j : J, T2Space (F.obj j) := fun j => inferInstance
  obtain ⟨u⟩ := @TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system J _ F _ hne hcompact ht2
  refine ⟨fun j => (u.1 j).1, ?_, fun j => (u.1 j).2⟩
  intro j k f
  exact congrArg Subtype.val (u.2 f)

end OMA.P_mo_393746

theorem OMA.solution : type_of% @OMA.S_mo_393746.main :=
  OMA.P_mo_393746.solution
