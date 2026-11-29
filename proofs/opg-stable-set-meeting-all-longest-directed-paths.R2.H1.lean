import OMAReductions.R_opg_stable_set_meeting_all_longest_directed_paths_R2

-- Credit: @dogaozden

open OMA.S_opg_stable_set_meeting_all_longest_directed_paths in
theorem OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2.H1_holds :
    OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2.H1 := by
  intro N D hac
  refine ⟨{v | ∀ u, ¬ D.Adj u v}, ?_, ?_⟩
  · intro u _ v hv _ huv
    exact hv u huv
  · intro n p hp hmax
    refine ⟨0, ?_⟩
    intro u hu
    -- every vertex of the path is reachable from its start
    have hreach : ∀ (k : ℕ) (hk : k < n + 1),
        Relation.ReflTransGen D.Adj (p 0) (p ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro hk; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        have harc := hp.2 ⟨k, by omega⟩
        exact (ih (by omega)).tail harc
    by_cases hmem : u ∈ Set.range p
    · obtain ⟨⟨k, hk⟩, rfl⟩ := hmem
      exact hac (p 0) (Relation.TransGen.tail' (hreach k hk) hu)
    · have hinj : Function.Injective (Fin.cons u p : Fin (n + 2) → Fin N) :=
        Fin.cons_injective_iff.2 ⟨hmem, hp.1⟩
      have hq : IsDirectedPath D (Fin.cons u p : Fin (n + 2) → Fin N) := by
        refine ⟨hinj, ?_⟩
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hu
        · have := hp.2 j
          simpa [← Fin.succ_castSucc] using this
      have := hmax (n + 1) _ hq
      omega
