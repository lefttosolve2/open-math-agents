import OMAStatements.S_mo_408690
import Mathlib

open CategoryTheory Limits HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped Simplicial MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_408690.main := by
  intro n m k K _ f
  have h : SSet.anodyneExtensions (Δ[n] ◁ (Λ[m + 1, k] : SSet.Subcomplex _).ι) :=
    (SSet.anodyneExtensions.horn_ι k).whiskerLeft Δ[n]
  have hl : HasLiftingProperty (Δ[n] ◁ (Λ[m + 1, k] : SSet.Subcomplex _).ι) (terminal.from K) :=
    h _ (mem_fibrations (terminal.from K))
  have sq : CommSq f (Δ[n] ◁ (Λ[m + 1, k] : SSet.Subcomplex _).ι) (terminal.from K)
      (terminal.from _) := ⟨by simp⟩
  exact ⟨sq.lift, by simp⟩
