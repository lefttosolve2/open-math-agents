import OMAStatements.S_mo_368178

open OMA.S_mo_368178
open scoped BigOperators

private def pathEdge (a b : Fin 5) : Prop :=
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 4) ∨
    (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 1)

private instance : DecidableRel pathEdge := fun a b => by unfold pathEdge; infer_instance

private def graph : SimpleGraph (Fin 5) where
  Adj := pathEdge
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel pathEdge)

private def first : Equiv.Perm (Fin 5) := Equiv.refl _
private def second : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2

private def firstProfile (i : Fin 5) : ℕ := remainingDegree graph first i i
private def secondProfile (i : Fin 5) : ℕ := remainingDegree graph second i i

private theorem greedyFirst : greedy graph first := by
  unfold greedy
  decide

private theorem secondDominates : majorizes secondProfile firstProfile := by
  unfold majorizes
  decide

private theorem firstFails : ¬ majorizes firstProfile secondProfile := by
  intro h
  have hex : ∃ t : Finset (Fin 5), t.card = 2 ∧ 4 ≤ ∑ i ∈ t, firstProfile i := by
    obtain ⟨t, ht, hs⟩ := h {0, 1}
    exact ⟨t, ht.trans (by decide), (show 4 ≤ ∑ i ∈ ({0, 1} : Finset (Fin 5)),
      secondProfile i by decide).trans hs⟩
  exact (by decide : ¬ ∃ t : Finset (Fin 5), t.card = 2 ∧
    4 ≤ ∑ i ∈ t, firstProfile i) hex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368178.main) := by
  intro h
  exact firstFails (h 5 graph first greedyFirst second secondDominates)
