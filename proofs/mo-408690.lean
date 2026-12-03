import OMAStatements.S_mo_408690

open CategoryTheory SSet.modelCategoryQuillen
open scoped Simplicial MonoidalCategory

namespace OMA.P_mo_408690

open OMA.S_mo_408690

private lemma exists_lift_of_hasLiftingProperty {X Y Z W : SSet} {i : X ⟶ Y} {p : Z ⟶ W}
    (h : HasLiftingProperty i p) (f : X ⟶ Z) (g : Y ⟶ W) (w : f ≫ p = i ≫ g) :
    ∃ l : Y ⟶ Z, i ≫ l = f := by
  have sq : CommSq f i p g := ⟨w⟩
  obtain ⟨⟨hl⟩⟩ := h.sq_hasLift sq
  exact ⟨hl.l, hl.fac_left⟩

theorem solution :
    ∀ (n m : ℕ) (k : Fin (m + 2)) (K : SSet) [SSet.KanComplex K]
      (f : (Δ[n] ⊗ (Λ[m + 1, k] : SSet)) ⟶ K),
      ∃ F : (Δ[n] ⊗ Δ[m + 1]) ⟶ K, (Δ[n] ◁ Λ[m + 1, k].ι) ≫ F = f := by
  intro n m k K _ f
  have h1 : SSet.anodyneExtensions (Δ[n] ◁ Λ[m + 1, k].ι) :=
    (SSet.anodyneExtensions.horn_ι k).whiskerLeft Δ[n]
  have h2 : HomotopicalAlgebra.fibrations SSet (Limits.terminal.from K) :=
    (HomotopicalAlgebra.fibration_iff (Limits.terminal.from K)).mp
      ((HomotopicalAlgebra.isFibrant_iff K).mp inferInstance)
  have hlp : HasLiftingProperty (Δ[n] ◁ Λ[m + 1, k].ι) (Limits.terminal.from K) :=
    h1 _ h2
  exact exists_lift_of_hasLiftingProperty hlp f (Limits.terminal.from _) (by simp)

end OMA.P_mo_408690

theorem OMA.solution : type_of% @OMA.S_mo_408690.main := OMA.P_mo_408690.solution
