import OMAStatements.S_mo_468866

/- Crux: For every universe u and every type Y : Type u equipped with a
topology and a ConnectedSpace instance, every function f : Y → PEmpty.{u + 1}
implies False. -/

open OMA.S_mo_468866
open scoped Manifold ContDiff

universe u

local instance : T2Space PEmpty.{u + 1} := by
  constructor
  intro x
  exact isEmptyElim x

local instance : ChartedSpace (EuclideanModel 0) PEmpty.{u + 1} :=
  ChartedSpace.empty (EuclideanModel 0) PEmpty.{u + 1}

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468866.main) := by
  intro realizable
  obtain ⟨Y, topology, _, _, _, _, _, connected, f, _⟩ :=
    realizable 3 (by decide) 0 0 PEmpty 0
  letI : TopologicalSpace Y := topology
  letI : ConnectedSpace Y := connected
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  exact isEmptyElim (f y)
