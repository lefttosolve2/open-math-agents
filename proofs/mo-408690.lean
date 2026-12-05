import OMAStatements.S_mo_408690

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra SSet
open scoped Simplicial MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_408690.main := by
  intro n m k K _ f
  -- The product inclusion is anodyne. The pushout-product proof filters
  -- the simplex by its faces and uses the horn pairing on each cell.
  let i := Δ[n] ◁ Λ[m + 1, k].ι
  have hi : anodyneExtensions i :=
    (anodyneExtensions.horn_ι k).whiskerLeft Δ[n]
  have hlift : HasLiftingProperty i (terminal.from K) := by
    apply hi
    rw [← fibration_iff]
    infer_instance
  let sq : CommSq f i (terminal.from K) (terminal.from _) := ⟨by subsingleton⟩
  exact ⟨sq.lift, sq.fac_left⟩
