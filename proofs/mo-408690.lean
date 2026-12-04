import OMAStatements.S_mo_408690

namespace OMA.X_mo_408690
open CategoryTheory Limits SSet HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped Simplicial MonoidalCategory

theorem main' :
    ∀ (n m : ℕ) (k : Fin (m + 2)) (K : SSet) [SSet.KanComplex K]
      (f : (Δ[n] ⊗ (Λ[m + 1, k] : SSet)) ⟶ K),
      ∃ F : (Δ[n] ⊗ Δ[m + 1]) ⟶ K, (Δ[n] ◁ Λ[m + 1, k].ι) ≫ F = f := by
  intro n m k K _ f
  have h1 : anodyneExtensions (Δ[n] ◁ Λ[m + 1, k].ι) :=
    (anodyneExtensions.horn_ι k).whiskerLeft _
  have h2 : fibrations SSet (terminal.from K) := by
    rw [← HomotopicalAlgebra.fibration_iff]; infer_instance
  have := h1 _ h2
  have sq : CommSq f (Δ[n] ◁ Λ[m + 1, k].ι) (terminal.from K) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

end OMA.X_mo_408690

theorem OMA.solution : type_of% @OMA.S_mo_408690.main := by
  exact OMA.X_mo_408690.main'
