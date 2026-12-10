import OMAStatements.S_mo_206792
import Mathlib

/-!
Take for the arrows the sigma type of all triples (x, y, f) with f : x ⟶ y. Source and target are
the first two components, the unit at x is the identity of x and the product of two composable
triples is the composite (with a transport along the equality of the middle endpoints). The fiber
over (x, y) is then in bijection with the hom set x ⟶ y, and this bijection sends identities to
units and composites to products.
-/

open CategoryTheory OMA.S_mo_206792 in
theorem OMA.solution : type_of% @OMA.S_mo_206792.main := by
  intro O _
  refine ⟨Σ (x : O) (y : O), (x ⟶ y),
    { src := fun a => a.1
      tgt := fun a => a.2.1
      unit := fun x => ⟨x, x, 𝟙 x⟩
      mul := fun f g h => ⟨f.1, g.2.1, f.2.2 ≫ eqToHom h ≫ g.2.2⟩
      src_unit := fun _ => rfl
      tgt_unit := fun _ => rfl
      src_mul := fun _ _ _ => rfl
      tgt_mul := fun _ _ _ => rfl
      unit_mul := by
        rintro ⟨x, y, f⟩
        simp
      mul_unit := by
        rintro ⟨x, y, f⟩
        simp
      assoc := by
        rintro ⟨x, y, f⟩ ⟨y', z, g⟩ ⟨z', w, k⟩ h j
        change y = y' at h
        change z = z' at j
        subst h j
        simp },
    fun x y =>
      { toFun := fun f => ⟨⟨x, y, f⟩, rfl, rfl⟩
        invFun := fun p : {f : Σ (x : O) (y : O), (x ⟶ y) // f.1 = x ∧ f.2.1 = y} =>
          eqToHom p.2.1.symm ≫ p.1.2.2 ≫ eqToHom p.2.2
        left_inv := by
          intro f
          simp
        right_inv := by
          rintro ⟨⟨a, b, f⟩, ha, hb⟩
          change a = x at ha
          change b = y at hb
          subst ha hb
          apply Subtype.ext
          simp }, fun _ => rfl, ?_⟩
  intro x y z f g
  show (⟨x, z, f ≫ g⟩ : Σ (x : O) (y : O), (x ⟶ y)) = ⟨x, z, f ≫ eqToHom rfl ≫ g⟩
  simp
