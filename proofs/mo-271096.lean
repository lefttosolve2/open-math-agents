import OMAStatements.S_mo_271096
import Mathlib

/-!
A subfunctor of the constant singleton presheaf is the same thing as a set of objects closed
under precomposition (the objects over which the unique section belongs to the subfunctor).
All sections are equal, so compatibility and uniqueness of amalgamations are automatic, and the
sheaf condition says exactly that an object covered by a sieve whose domains all lie in the set
lies in the set.  This gives an order isomorphism between J-ideals and subterminal sheaves.
-/

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_271096.main := by
  intro C _ J
  refine ⟨{
    toFun := fun I => ⟨{ obj := fun U => {_x | U.unop ∈ I.val}
                         map := fun i _ hx => I.2.1 i.unop hx }, ?_⟩
    invFun := fun F =>
      ⟨{X | (PUnit.unit : (OMA.S_mo_271096.OneP C).obj (op X)) ∈ F.val.obj (op X)}, ?_, ?_⟩
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := ?_ }⟩
  · refine fun X S hS x _ => ?_
    have hX : X ∈ I.val := I.2.2 X S hS (fun f hf => (x f hf).2)
    exact ⟨⟨PUnit.unit, hX⟩, fun Y f h => Subtype.ext rfl, fun y _ => Subtype.ext rfl⟩
  · intro X Y f hX
    exact F.val.map f.op hX
  · intro X S hS hall
    obtain ⟨t, -, -⟩ := F.2 S hS (fun Y f hf => ⟨PUnit.unit, hall f hf⟩)
      (fun _ _ _ _ _ _ _ _ _ _ => Subtype.ext rfl)
    exact t.2
  · exact fun I => Subtype.ext (Set.ext fun _ => Iff.rfl)
  · exact fun F => Subtype.ext (Subfunctor.ext (funext fun U => Set.ext fun _ => Iff.rfl))
  · intro a b
    constructor
    · intro h X hX
      exact h (op X) (show (PUnit.unit : (OMA.S_mo_271096.OneP C).obj (op X)) ∈ _ from hX)
    · intro h U _ hx
      exact h hx
