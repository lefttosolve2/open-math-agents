import OMAStatements.S_mo_409117
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Sublists
import Mathlib.Data.Real.Basic

open Finset OMA.S_mo_409117

theorem OMA.solution : type_of% @OMA.S_mo_409117.main := by
  intro V E _ _ _ _ N edges covers optimize best
  let L := N.preservingSublists edges optimize
  let size : List E → ℕ := fun s => s.toFinset.card
  have memL (s : List E) : s ∈ L ↔ List.Sublist s edges ∧
      N.balance (optimize s.toFinset) N.source = N.balance (optimize univ) N.source := by
    simp [L, Network.preservingSublists, List.mem_sublists]
  have full : edges.toFinset = univ := by
    ext e
    simp [covers e]
  have edges_mem : edges ∈ L := (memL _).mpr ⟨List.Sublist.refl _, by rw [full]⟩
  have toFull (s : Finset E) (f : E → ℝ) (hf : N.Feasible s f) :
      N.Feasible univ f := ⟨hf.1, hf.2.1, subset_univ _⟩
  change N.Optimal univ (N.minSupportMaxFlow edges optimize) ∧ _
  rw [Network.minSupportMaxFlow]
  change (N.Optimal univ (match L.argmin size with
      | some s => optimize s.toFinset
      | none => optimize univ)) ∧ _
  cases hmin : L.argmin size with
  | none =>
    have hEmpty : L = [] := List.argmin_eq_none.mp hmin
    simp [hEmpty] at edges_mem
  | some s =>
    have hs : s ∈ L.argmin size := by simp [hmin]
    have hVal := ((memL s).mp (List.argmin_mem hs)).2
    have hFull : N.Feasible univ (optimize s.toFinset) :=
      toFull _ _ (best s.toFinset).1
    refine ⟨⟨hFull, ?_⟩, ?_⟩
    · intro g hg
      rw [hVal]
      exact (best univ).2 g hg
    · intro g hg
      let t := edges.filter fun e => decide (e ∈ positiveEdges g)
      have ht : t.toFinset = positiveEdges g := by
        ext e
        simp [t, covers e]
      have hFeasible : N.Feasible t.toFinset g := by
        rw [ht]
        exact ⟨hg.1.1, hg.1.2.1, subset_rfl⟩
      have hgVal : N.balance g N.source = N.balance (optimize univ) N.source :=
        le_antisymm ((best univ).2 g hg.1) (hg.2 _ (best univ).1)
      have htVal : N.balance (optimize t.toFinset) N.source =
          N.balance (optimize univ) N.source :=
        le_antisymm ((best univ).2 _ (toFull _ _ (best t.toFinset).1))
          (hgVal ▸ (best t.toFinset).2 g hFeasible)
      have ht_mem : t ∈ L := (memL t).mpr ⟨List.filter_sublist, htVal⟩
      have hCard : size s ≤ size t := List.le_of_mem_argmin ht_mem hs
      change s.toFinset.card ≤ t.toFinset.card at hCard
      exact (card_le_card (best s.toFinset).1.2.2).trans (ht ▸ hCard)
