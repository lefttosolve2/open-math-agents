import OMAStatements.S_mo_409117

open OMA.S_mo_409117 Finset List

theorem OMA.solution : type_of% @OMA.S_mo_409117.main := by
  intro V E _ _ _ _ N edges hedges optimize h
  have mono {s t : Finset E} {f : E → ℝ} (hf : N.Feasible s f) (hst : s ⊆ t) :
      N.Feasible t f := ⟨hf.1,hf.2.1,hf.2.2.trans hst⟩
  have es : edges.toFinset = univ := by ext e; simp [hedges]
  let P := N.preservingSublists edges optimize
  have hp (s : List E) (hs : s.Sublist edges)
      (hv : N.balance (optimize s.toFinset) N.source = N.balance (optimize univ) N.source) :
      s ∈ P := by
    unfold P Network.preservingSublists
    simp [List.mem_sublists, hs, hv]
  have hp' {s : List E} (hs : s ∈ P) :
      N.balance (optimize s.toFinset) N.source = N.balance (optimize univ) N.source := by
    unfold P Network.preservingSublists at hs
    exact of_decide_eq_true (List.mem_filter.mp hs).2
  have he : edges ∈ P := hp edges (List.Sublist.refl _) (by rw [es])
  have H (g : E → ℝ) (hg : N.Optimal univ g) : ∃ s ∈ P, s.toFinset = positiveEdges g := by
    let s := edges.filter fun e => decide (e ∈ positiveEdges g)
    have eq : s.toFinset = positiveEdges g := by ext e; simp [s, hedges]
    have hg' : N.Feasible s.toFinset g := ⟨hg.1.1,hg.1.2.1,by rw [eq]⟩
    have le₁ := (h s.toFinset).2 g hg'
    have le₂ := (h univ).2 (optimize s.toFinset) (mono (h s.toFinset).1 (subset_univ _))
    have H := hg.2 (optimize univ) (h univ).1
    exact ⟨s,hp s filter_sublist (le_antisymm le₂ (H.trans le₁)),eq⟩
  dsimp only
  unfold Network.minSupportMaxFlow
  change (match P.argmin (fun s => s.toFinset.card) with
    | some s => optimize s.toFinset
    | none => optimize univ) |> fun f => N.Optimal univ f ∧
      ∀ g, N.Optimal univ g → (positiveEdges f).card ≤ (positiveEdges g).card
  cases eq : P.argmin (fun s => s.toFinset.card) with
  | none =>
    have ep := List.argmin_eq_none.mp eq
    rw [ep] at he
    exact False.elim (List.not_mem_nil he)
  | some s =>
    have hm : s ∈ P.argmin (fun s => s.toFinset.card) := by simp [eq]
    have hpres := hp' (List.argmin_mem hm)
    refine ⟨⟨mono (h s.toFinset).1 (subset_univ _), fun g hg => ?_⟩, ?_⟩
    · rw [hpres]
      exact (h univ).2 g hg
    · intro g hg
      obtain ⟨t,ht,ht'⟩ := H g hg
      have hmin : s.toFinset.card ≤ t.toFinset.card := List.le_of_mem_argmin (f := fun l : List E => l.toFinset.card) ht hm
      rw [ht'] at hmin
      exact (card_le_card (h s.toFinset).1.2.2).trans hmin
