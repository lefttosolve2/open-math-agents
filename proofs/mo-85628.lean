import OMAStatements.S_mo_85628
import Mathlib

/-! Counterexample with posets: `C = Fin 1`, `D = Fin 2`, `L` the inclusion of the bottom,
`R` constant (which has the right adjoint picking the top). Every morphism of a poset is epi,
`L` is faithful, but the top `1` is not isomorphic to `L c = 0`. -/

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85628.main) := by
  intro h
  let l : Fin 1 → Fin 2 := fun _ => 0
  let u : Fin 2 → Fin 1 := fun _ => 0
  let g : Fin 1 → Fin 2 := fun _ => 1
  have hl : Monotone l := fun _ _ _ => le_rfl
  have hu : Monotone u := fun _ _ _ => le_rfl
  have hg : Monotone g := fun _ _ _ => le_rfl
  have gc1 : GaloisConnection l u := by
    intro a b
    constructor
    · intro _; exact le_of_eq (Subsingleton.elim _ _)
    · intro _; exact Fin.zero_le b
  have gc2 : GaloisConnection u g := by
    intro a b
    constructor
    · intro _; exact Fin.le_last a
    · intro _; exact le_of_eq (Subsingleton.elim _ _)
  let L : Fin 1 ⥤ Fin 2 := hl.functor
  let R : Fin 2 ⥤ Fin 1 := hu.functor
  have adj : L ⊣ R := gc1.adjunction
  haveI hfaith : L.Faithful := ⟨fun {_ _} _ _ _ => Subsingleton.elim _ _⟩
  haveI hR : R.IsLeftAdjoint := ⟨_, ⟨gc2.adjunction⟩⟩
  have hepi : Epi (adj.counit.app (1 : Fin 2)) := ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨c, ⟨e⟩⟩ := h (Fin 1) (Fin 2) L R adj hfaith hR 1 hepi
  have hle : (1 : Fin 2) ≤ L.obj c := e.inv.le
  have h0 : L.obj c = 0 := rfl
  rw [h0] at hle
  exact absurd hle (by decide)
