import OMAStatements.S_mo_335946

open OMA.S_mo_335946 AlgebraicGeometry CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_335946.main := by
  intro n k G H e A hA
  let B : {I : Finset (Fin (n + 1)) // I.card = n - k} → Chart H := fun i =>
    { mem := fun S z => (A i).mem S (e.inv.app (op S) z)
      restrict := fun {S T} f {z} hz => by
        have hnat := congrArg (fun φ => φ z) (e.inv.naturality f.op)
        dsimp at hnat
        rw [hnat]
        exact (A i).restrict f hz }
  refine ⟨B, ?_, ?_, ?_⟩
  · intro S z
    obtain ⟨U, hU1, hU2⟩ := hA S (e.inv.app (op S) z)
    refine ⟨U, hU1, fun i T f => ?_⟩
    have hnat := congrArg (fun φ => φ z) (e.inv.naturality f.op)
    dsimp [B] at hnat ⊢
    rw [hnat]
    exact hU2 i T f
  · intro i S z
    rfl
  · intro i
    refine ⟨{
      hom := {
        app := fun S => TypeCat.ofHom fun x => ⟨e.hom.app S x.1, by
          dsimp [B]
          have hid : e.inv.app (op S.unop) (e.hom.app S x.1) = x.1 := by simp
          rw [hid]
          exact x.2⟩
        naturality := fun S T f => by
          ext x
          exact Subtype.ext (congrArg (fun φ => φ x.1) (e.hom.naturality f))
      }
      inv := {
        app := fun S => TypeCat.ofHom fun y => ⟨e.inv.app S y.1, y.2⟩
        naturality := fun S T f => by
          ext y
          exact Subtype.ext (congrArg (fun φ => φ y.1) (e.inv.naturality f))
      }
      hom_inv_id := by
        ext S x
        apply Subtype.ext
        dsimp
        exact congrArg (fun η => η.app S x.1) e.hom_inv_id
      inv_hom_id := by
        ext S y
        apply Subtype.ext
        dsimp
        exact congrArg (fun η => η.app S y.1) e.inv_hom_id
    }, ?_⟩
    intro S x
    rfl
