import OMAStatements.S_mo_495960
import Mathlib
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_495960.main := by
  intro E F _ _ L R a
  constructor
  · intro h
    constructor
    intro Y Z f g e
    apply (cancel_epi (a.counit.app Y)).1
    calc a.counit.app Y ≫ f = L.map (R.map f) ≫ a.counit.app Z := (a.counit.naturality f).symm
         _ = L.map (R.map g) ≫ a.counit.app Z := by rw [e]
         _ = a.counit.app Y ≫ g := a.counit.naturality g
  · intro h Y
    constructor
    intro Z f g e
    apply R.map_injective
    have q := congrArg R.map e
    have q' := congrArg (fun k => a.unit.app (R.obj Y) ≫ k) q
    simp only [Functor.map_comp, ← Category.assoc, a.right_triangle_components] at q'
    change 𝟙 (R.obj Y) ≫ R.map f = 𝟙 (R.obj Y) ≫ R.map g at q'
    simpa only [Category.id_comp] using q'
