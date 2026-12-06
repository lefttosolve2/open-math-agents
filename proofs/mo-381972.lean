import OMAStatements.S_mo_381972
import Mathlib

/-!
# Proof of mo-381972: Counterexample to differential rig initiality on Type

We verify the functoriality laws for `D X = Nat × X`, construct the natural distributivity
equivalence `D (X ⊕ Y) ≃ D X ⊕ D Y`, construct the natural Leibniz equivalence
`D (X × Y) ≃ (D X × Y) ⊕ (X × D Y)` via parity splitting `Nat ≃ Nat ⊕ Nat`, and show
`D PUnit` is not initial by taking `X = Empty`.
-/

namespace OMA.P_mo_381972

open OMA.S_mo_381972

theorem main_proof : type_of% @OMA.S_mo_381972.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X x
    rfl
  · intro X Y Z f g x
    rfl
  · let s : ∀ X Y : Type, D (X ⊕ Y) ≃ (D X ⊕ D Y) := fun X Y =>
      { toFun := fun ⟨n, xy⟩ => xy.elim (fun x => Sum.inl ⟨n, x⟩) (fun y => Sum.inr ⟨n, y⟩)
        invFun := fun sxy => sxy.elim (fun ⟨n, x⟩ => ⟨n, Sum.inl x⟩) (fun ⟨n, y⟩ => ⟨n, Sum.inr y⟩)
        left_inv := fun ⟨n, xy⟩ => by cases xy <;> rfl
        right_inv := fun sxy => by rcases sxy with ⟨n, x⟩ | ⟨n, y⟩ <;> rfl }
    refine ⟨s, fun X Y X' Y' f g ⟨n, xy⟩ => ?_⟩
    cases xy <;> rfl
  · let p : ∀ X Y : Type, D (X × Y) ≃ ((D X × Y) ⊕ (X × D Y)) := fun X Y =>
      { toFun := fun ⟨n, x, y⟩ =>
          if n % 2 = 0 then Sum.inl (⟨n / 2, x⟩, y) else Sum.inr (x, ⟨n / 2, y⟩)
        invFun := fun sxy => sxy.elim
          (fun ⟨⟨k, x⟩, y⟩ => ⟨2 * k, x, y⟩)
          (fun ⟨x, ⟨k, y⟩⟩ => ⟨2 * k + 1, x, y⟩)
        left_inv := fun ⟨n, x, y⟩ => by
          by_cases h : n % 2 = 0
          · simp only [h, ↓reduceIte, Sum.elim_inl]
            exact Prod.ext (by omega) rfl
          · simp only [h, ↓reduceIte, Sum.elim_inr]
            exact Prod.ext (by omega) rfl
        right_inv := fun sxy => by
          rcases sxy with ⟨⟨k, x⟩, y⟩ | ⟨x, ⟨k, y⟩⟩
          · simp
          · simp [Nat.add_div] }
    refine ⟨p, fun X Y X' Y' f g ⟨n, x, y⟩ => ?_⟩
    by_cases h : n % 2 = 0 <;> simp [p, dmap, Prod.map, h]
  · intro hinit
    rcases hinit Empty with ⟨f, -, -⟩
    exact (f (0, PUnit.unit)).elim

end OMA.P_mo_381972

theorem OMA.solution : type_of% @OMA.S_mo_381972.main := OMA.P_mo_381972.main_proof
