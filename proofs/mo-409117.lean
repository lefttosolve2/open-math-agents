import OMAStatements.S_mo_409117
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_409117.main := by
  classical
  intro V E _ _ _ _ N edges hedges optimize hopt
  simp only
  set M := N.balance (optimize univ) N.source with hM
  have feasU : ∀ s, N.Feasible univ (optimize s) := fun s =>
    ⟨(hopt s).1.1, (hopt s).1.2.1, Finset.subset_univ _⟩
  have leM : ∀ g, N.Feasible univ g → N.balance g N.source ≤ M := fun g hg => (hopt univ).2 g hg
  -- the witness list for an optimal g
  have key : ∀ g, N.Optimal univ g →
      ∃ t ∈ N.preservingSublists edges optimize, t.toFinset = OMA.S_mo_409117.positiveEdges g := by
    intro g hg
    refine ⟨edges.filter (fun e => decide (e ∈ OMA.S_mo_409117.positiveEdges g)), ?_, ?_⟩
    · have ht : (edges.filter (fun e => decide (e ∈ OMA.S_mo_409117.positiveEdges g))).toFinset
          = OMA.S_mo_409117.positiveEdges g := by
        ext e; simp [hedges e]
      unfold OMA.S_mo_409117.Network.preservingSublists
      rw [List.mem_filter]
      refine ⟨List.mem_sublists.2 List.filter_sublist, ?_⟩
      rw [ht]
      simp only [decide_eq_true_eq]
      apply le_antisymm (leM _ (feasU _))
      have h1 : N.Feasible (OMA.S_mo_409117.positiveEdges g) g :=
        ⟨hg.1.1, hg.1.2.1, le_refl _⟩
      have h2 := (hopt (OMA.S_mo_409117.positiveEdges g)).2 g h1
      have h3 := hg.2 _ (feasU univ)
      exact le_trans h3 h2
    · ext e; simp [hedges e]
  obtain ⟨t0, ht0, -⟩ := key (optimize univ) (hopt univ)
  unfold OMA.S_mo_409117.Network.minSupportMaxFlow
  cases hs : (N.preservingSublists edges optimize).argmin (fun s => s.toFinset.card) with
  | none =>
    rw [List.argmin_eq_none] at hs
    rw [hs] at ht0; simp at ht0
  | some s =>
    simp only
    have hsmem : s ∈ N.preservingSublists edges optimize := List.argmin_mem hs
    have hval : N.balance (optimize s.toFinset) N.source = M := by
      unfold OMA.S_mo_409117.Network.preservingSublists at hsmem
      rw [List.mem_filter] at hsmem
      simpa using hsmem.2
    refine ⟨⟨feasU _, fun g hg => hval ▸ leM g hg⟩, ?_⟩
    intro g hg
    obtain ⟨t, ht, htg⟩ := key g hg
    have hnl := List.not_lt_of_mem_argmin ht hs
    rw [htg] at hnl
    have hsub := (hopt s.toFinset).1.2.2
    calc (OMA.S_mo_409117.positiveEdges (optimize s.toFinset)).card ≤ s.toFinset.card :=
          Finset.card_le_card hsub
      _ ≤ _ := not_lt.1 hnl
