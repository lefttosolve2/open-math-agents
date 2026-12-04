import OMAStatements.S_arxiv_2302_00352

-- Problem: Flip-width: Cops and Robber on dense graphs
-- Upstream: formal-conjectures statements/arxiv-2302.00352.lean:0 (declaration OMA.S_arxiv_2302_00352.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


namespace OMA.S_arxiv_2302_00352.ProofFlip

open OMA.S_arxiv_2302_00352

theorem isFlip_compl_of {V : Type} {G H : SimpleGraph V} {k : ℕ} (h : IsFlip G H k) :
    IsFlip Gᶜ H k := by
  obtain ⟨part, toggle, hsymm, hH⟩ := h
  refine ⟨part, fun a b => ¬ toggle a b, ⟨fun a b hab hba => hab (hsymm.symm b a hba)⟩, ?_⟩
  intro v w hvw
  rw [hH v w hvw, SimpleGraph.compl_adj]
  tauto

theorem isFlip_compl_iff {V : Type} (G H : SimpleGraph V) (k : ℕ) :
    IsFlip Gᶜ H k ↔ IsFlip G H k :=
  ⟨fun h => by simpa using isFlip_compl_of h, isFlip_compl_of⟩

theorem isFlip_self_compl {V : Type} (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    IsFlip G Gᶜ k := by
  refine ⟨fun _ => ⟨0, hk⟩, fun _ _ => True, ⟨fun _ _ h => h⟩, ?_⟩
  intro v w hvw
  rw [SimpleGraph.compl_adj]
  tauto

/-- Every width that wins on the complement also wins on the graph. -/
theorem wins_of_compl {V : Type} (G : SimpleGraph V) (r : ℕ∞) (k : ℕ)
    (h : ∀ v, Wins (fun H ↦ IsFlip Gᶜ H k) r Gᶜ v) :
    ∀ v, Wins (fun H ↦ IsFlip G H k) r G v := by
  have hL : (fun H ↦ IsFlip Gᶜ H k) = (fun H ↦ IsFlip G H k) :=
    funext fun H => propext (isFlip_compl_iff G H k)
  rw [hL] at h
  intro v
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exfalso
    cases h v with
    | move _ _ H hH _ =>
      obtain ⟨part, _, _, _⟩ := hH
      subst hk
      exact (part v).elim0
  · exact Wins.move G v Gᶜ (isFlip_self_compl G hk) (fun w _ _ => h w)

theorem set_eq {V : Type} (G : SimpleGraph V) (r : ℕ∞) :
    {k | ∀ v, Wins (fun H ↦ IsFlip Gᶜ H k) r Gᶜ v} =
      {k | ∀ v, Wins (fun H ↦ IsFlip G H k) r G v} := by
  ext k
  constructor
  · exact wins_of_compl G r k
  · intro h
    apply wins_of_compl Gᶜ r k
    simpa using h

end OMA.S_arxiv_2302_00352.ProofFlip

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00352.main := by
  intro V _ G r
  unfold OMA.S_arxiv_2302_00352.flipWidth
  rw [OMA.S_arxiv_2302_00352.ProofFlip.set_eq]

