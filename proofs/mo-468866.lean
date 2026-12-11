import OMAStatements.S_mo_468866

open OMA.S_mo_468866
open AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468866.main) := by
  intro h
  letI : ChartedSpace (EuclideanModel 0) (PEmpty : Type _) :=
    ChartedSpace.empty _ _
  obtain ⟨Y, t, ht, hs, hc, hm, hp, hn, f, hf, o, he⟩ :=
    @h 3 (by decide) 0 0 (PEmpty : Type _) inferInstance
      inferInstance inferInstance inferInstance inferInstance 0
  obtain ⟨y⟩ := hn.toNonempty
  exact PEmpty.elim (f y)
