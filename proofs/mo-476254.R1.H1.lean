import OMAReductions.R_mo_476254_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_476254

theorem OMA.solution : OMA.R_mo_476254_R1.H1 := by
  classical
  intro n op hn hassoc hcomm hstab
  have hsingle (a : Fin n) : ∃ w, op a w = w := by
    obtain ⟨k, hk⟩ := hstab a
    exact ⟨_, hk⟩
  -- Multiplying two witnesses preserves the fixed points of either factor.
  have hleft (a u v : Fin n) (h : op a u = u) : op a (op u v) = op u v :=
    ((hassoc a u v).symm).trans (congrArg (fun t => op t v) h)
  have hright (a u v : Fin n) (h : op a v = v) : op a (op u v) = op u v :=
    calc
      op a (op u v) = op a (op v u) := congrArg (op a) (hcomm u v)
      _ = op v u := hleft a v u h
      _ = op u v := hcomm v u
  have hcommon (s : Finset (Fin n)) : ∃ z, ∀ a ∈ s, op a z = z := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨⟨0, hn⟩, fun a ha => (Finset.notMem_empty a ha).elim⟩
    | @insert a s _ ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := hsingle a
      refine ⟨op u v, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hright _ _ _ hv
      · exact hleft _ _ _ (hu b hb)
  obtain ⟨z, hz⟩ := hcommon Finset.univ
  refine ⟨z, fun a => ?_⟩
  have ha : op a z = z := hz a (Finset.mem_univ a)
  exact ⟨ha, (hcomm z a).trans ha⟩
