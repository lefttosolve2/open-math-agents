import OMAStatements.S_mo_370196
import Mathlib

/-!
Through the Frobenius, `R` is an `R`-module with `r • x = r ^ p * x`. The equational criterion
for flatness (`Module.Flat.iff_forall_isTrivialRelation`) for this module is, definitionally,
exactly the stated condition.
-/

theorem OMA.solution : type_of% @OMA.S_mo_370196.main := by
  intro R _ p _ _
  let inst : Algebra R R := (frobenius R p).toAlgebra
  have key := @Module.Flat.iff_forall_isTrivialRelation R R _ _ inst.toModule
  unfold RingHom.Flat
  refine key.trans ?_
  exact ⟨fun h n a x hx => h hx, fun h l f x hx => h l f x hx⟩
