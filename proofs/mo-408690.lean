import OMAStatements.S_mo_408690
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

open CategoryTheory Simplicial MonoidalCategory Limits HomotopicalAlgebra

open SSet SSet.modelCategoryQuillen in
theorem OMA.solution : type_of% @OMA.S_mo_408690.main := by
  intro n m k K hK f
  have hhorn : SSet.anodyneExtensions (Λ[m + 1, k].ι) :=
    SSet.anodyneExtensions.horn_ι k
  have hprod : SSet.anodyneExtensions (Δ[n] ◁ Λ[m + 1, k].ι) :=
    SSet.anodyneExtensions.whiskerLeft hhorn Δ[n]
  haveI hfib : Fibration (terminal.from K) := hK
  haveI : HasLiftingProperty (Δ[n] ◁ Λ[m + 1, k].ι) (terminal.from K) :=
    hprod _ (mem_fibrations (terminal.from K))
  have sq : CommSq f (Δ[n] ◁ Λ[m + 1, k].ι) (terminal.from K) (terminal.from _) :=
    ⟨by simp⟩
  exact ⟨sq.lift, sq.fac_left⟩
