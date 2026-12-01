import OMAStatements.S_mo_406909

/-!
Disproof. Take the two-element poset `false < true` (in any universe, as a thin category) and the
bifunctor `F(X, Y) = ¬X`, contravariant in `X` and constant in `Y`. A wedge with vertex `P` needs
`P ≤ F(true, true) = false`, so the end exists and equals `false` (`false` with its unique maps is a
limit). But `F(false, false) = ¬false = true`, which is not isomorphic to `false`.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u' v'

/-- Two objects `false < true`. -/
structure PF5B : Type u' where
  b : Bool

/-- The thin category of `false ≤ true`, with morphisms in universe `v'`. -/
def pf5Cat : Category.{v'} PF5B.{u'} where
  Hom x y := ULift.{v'} (PLift (x.b ≤ y.b))
  id x := ⟨⟨le_rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma pf5_not_le {x y : Bool} (h : y ≤ x) : (!x) ≤ (!y) := by
  cases x <;> cases y <;> simp_all

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406909.main) := by
  intro h
  letI : Category PF5B := pf5Cat
  have hsub : ∀ (x y : PF5B) (f g : x ⟶ y), f = g := by
    intro x y f g
    rcases f with ⟨⟨f⟩⟩; rcases g with ⟨⟨g⟩⟩; rfl
  let F : PF5Bᵒᵖ ⥤ PF5B ⥤ PF5B :=
    { obj := fun X => (Functor.const PF5B).obj ⟨!X.unop.b⟩
      map := fun {X Y} f => (Functor.const PF5B).map
        (show (⟨!X.unop.b⟩ : PF5B) ⟶ ⟨!Y.unop.b⟩ from ⟨⟨pf5_not_le f.unop.down.down⟩⟩)
      map_id := fun _ => by ext; exact hsub _ _ _ _
      map_comp := fun _ _ => by ext; exact hsub _ _ _ _ }
  haveI : HasEnd F := by
    refine HasLimit.mk ⟨Multifork.ofι (multicospanIndexEnd F) (⟨false⟩ : PF5B)
      (fun _ => ⟨⟨Bool.false_le _⟩⟩) (fun _ => hsub _ _ _ _), ?_⟩
    refine Multifork.IsLimit.mk _ (fun s => ⟨⟨?_⟩⟩) (fun _ _ => hsub _ _ _ _)
      (fun _ _ _ => hsub _ _ _ _)
    have := (s.ι (⟨true⟩ : PF5B)).down.down
    exact this
  obtain ⟨i⟩ := h PF5B F
  have he : (end_ F).b ≤ false := (end_.π F (⟨true⟩ : PF5B)).down.down
  have hi : (!(end_ F).b) ≤ (end_ F).b := i.hom.down.down
  revert he hi
  cases (end_ F).b <;> decide
