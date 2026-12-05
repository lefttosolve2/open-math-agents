import OMAStatements.S_mo_321788
import Mathlib

/-! Take the diagonal `d n = (n, n)` and the only map to `Unit`. The coassociativity and counit
equations hold by computation, and an antipode would give `1 + S 1 = 0` in `ℕ`. -/

theorem OMA.solution : type_of% @OMA.S_mo_321788.main := by
  refine ⟨AddMonoidHom.prod (AddMonoidHom.id ℕ) (AddMonoidHom.id ℕ), 0, fun n => rfl, fun n => rfl,
    fun n => Prod.ext (Subsingleton.elim _ _) rfl, fun n => Prod.ext rfl (Subsingleton.elim _ _), ?_⟩
  rintro ⟨S, hS⟩
  have h := (hS 1).1
  change 1 + S 1 = 0 at h
  omega
