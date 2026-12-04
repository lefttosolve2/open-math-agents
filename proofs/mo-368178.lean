import OMAStatements.S_mo_368178
import Mathlib

open OMA.S_mo_368178

private def edge (i j : Fin 5) : Prop :=
  (i,j) ∈ ([(0,1),(0,2),(1,3),(2,4),(1,0),(2,0),(3,1),(4,2)] : List (Fin 5 × Fin 5))

private def graph : SimpleGraph (Fin 5) where
  Adj := edge
  symm := by
    constructor
    unfold edge
    decide
  loopless := by
    constructor
    unfold edge
    decide

private instance : DecidableRel graph.Adj := fun i j => by
  change Decidable (edge i j)
  unfold edge
  infer_instance

private def a := Equiv.refl (Fin 5)
private def b := Equiv.swap (0 : Fin 5) 2
private lemma hg : greedy graph a := by unfold greedy; decide
private def prof (p : Equiv.Perm (Fin 5)) := fun i => remainingDegree graph p i i
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma hm : majorizes (prof b) (prof a) := by unfold majorizes; decide
set_option maxRecDepth 10000 in
private lemma hn : ¬ majorizes (prof a) (prof b) := by
  intro h
  have h' := h ({0,1} : Finset (Fin 5))
  revert h'
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368178.main) := by
  intro h
  exact hn (h 5 graph a hg b hm)
