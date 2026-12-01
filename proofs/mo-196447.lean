import OMAStatements.S_mo_196447
import Mathlib
open OMA.S_mo_196447
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_196447.main := by
  apply isOpen_iff_mem_nhds.mpr
  intro p _
  apply Filter.mem_of_superset Filter.univ_mem
  intro q _
  let c := q.2 - q.1
  let e : Equiv ℝ ℝ := { toFun := fun x => x + c, invFun := fun x => x - c, left_inv := by intro x; simp, right_inv := by intro x; simp }
  let g : Bisection := ⟨e.toPartialEquiv, isOpen_univ, rfl, by change ContDiffOn ℝ ∞ (fun x : ℝ => x + c) Set.univ; fun_prop, by change ContDiffOn ℝ ∞ (fun x : ℝ => x - c) Set.univ; fun_prop⟩
  refine ⟨g, g, Relation.TransGen.single ⟨q.1, ⟨Set.mem_univ _, Set.mem_univ _⟩, rfl⟩, q.1, ⟨Set.mem_univ _, Set.mem_univ _⟩, ?_⟩
  apply Prod.ext
  · rfl
  · change q.1 + (q.2 - q.1) = q.2
    ring