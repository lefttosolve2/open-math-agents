import OMAStatements.S_mo_349745
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_349745.main := by
  intro V _ r
  refine ⟨?_, ?_⟩
  · -- existence: the quotient of the path category by r
    have hQ : Paths.lift (Paths.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor) = CategoryTheory.Quotient.functor r :=
      (Paths.lift_unique _ (CategoryTheory.Quotient.functor r) rfl).symm
    refine ⟨CategoryTheory.Quotient r, inferInstance, Paths.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor, ?_, ?_⟩
    · intro x y a b h
      rw [hQ]
      exact CategoryTheory.Quotient.sound r h
    · intro D _ p hp
      refine ⟨CategoryTheory.Quotient.lift r (Paths.lift p) (fun x y a b h => hp x y a b h), ?_, ?_⟩
      · show Paths.of V ⋙q
          (CategoryTheory.Quotient.functor r ⋙ CategoryTheory.Quotient.lift r (Paths.lift p)
            (fun x y a b h => hp x y a b h)).toPrefunctor = p
        rw [CategoryTheory.Quotient.lift_spec, Paths.lift_spec]
      · intro F' hF'
        apply CategoryTheory.Quotient.lift_unique
        apply Paths.lift_unique
        exact hF'
  · -- uniqueness up to strict isomorphism
    intro C D _ _ i j hi hj
    obtain ⟨F, hF, -⟩ := hi.2 D j hj.1
    obtain ⟨G, hG, -⟩ := hj.2 C i hi.1
    refine ⟨F, G, hF, hG, ?_, ?_⟩
    · apply (hi.2 C i hi.1).unique
      · show (i ⋙q F.toPrefunctor) ⋙q G.toPrefunctor = i
        rw [hF, hG]
      · rfl
    · apply (hj.2 D j hj.1).unique
      · show (j ⋙q G.toPrefunctor) ⋙q F.toPrefunctor = j
        rw [hG, hF]
      · rfl
