import OMAStatements.S_mo_370196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370196.main := by
  intro R _ p _ _
  unfold RingHom.Flat
  refine (@Module.Flat.iff_forall_isTrivialRelation R R _ _
    (@Algebra.toModule R R _ _ (frobenius R p).toAlgebra)).trans ?_
  constructor
  · intro h n a x hx
    exact h hx
  · intro h l f x hx
    exact h l f x hx
