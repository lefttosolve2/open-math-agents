import OMAStatements.S_mo_408690
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Simplicial
open scoped MonoidalCategory SSet.modelCategoryQuillen

theorem OMA.solution : type_of% @OMA.S_mo_408690.main := by
  intro n m k K _ f
  let i := Δ[n] ◁ Λ[m + 1, k].ι
  have hi : SSet.anodyneExtensions i :=
    (SSet.anodyneExtensions.horn_ι (n := m + 1) k).whiskerLeft Δ[n]
  have : HasLiftingProperty i (terminal.from K) :=
    hi (terminal.from K) (mem_fibrations (terminal.from K))
  have square : CommSq f i (terminal.from K) (terminal.from _) := ⟨by subsingleton⟩
  exact ⟨square.lift, square.fac_left⟩
