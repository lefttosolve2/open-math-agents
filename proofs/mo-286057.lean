import OMAStatements.S_mo_286057
import Mathlib

/-!
The hypothesis that every vertex of `Γ n` lies on an edge fails for `n = 1`
(a simple graph has no loops), so the statement holds vacuously.
-/

open OMA.S_mo_286057

theorem OMA.solution : type_of% @OMA.S_mo_286057.main := by
  intro ε _ _ Γ w hΓ _ _ _
  obtain ⟨u, hu⟩ := hΓ 1 0
  have : u = 0 := Subsingleton.elim _ _
  subst this
  exact absurd hu ((Γ 1).loopless.irrefl 0)
