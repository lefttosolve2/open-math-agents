import OMAStatements.S_mo_271281

-- Proof against a statement another account has sent (pull request 144833); not merged yet.
-- (=>) Noetherian spaces are compact. (<=) Each point has an open chart source embedding into
-- the Noetherian space B, hence Noetherian; finitely many cover the compact A.

open Set TopologicalSpace Topology

theorem OMA.solution : type_of% @OMA.S_mo_271281.main := by
  intro A B _ _ _ f hf
  constructor
  · intro h
    exact NoetherianSpace.isCompact univ
  · intro hc
    choose e he hfe using hf
    have hnoeth : ∀ a : A, NoetherianSpace ((e a).source) := by
      intro a
      have hemb : IsOpenEmbedding ((e a).source.restrict (e a)) :=
        (e a).isOpenEmbedding_restrict
      exact hemb.isInducing.noetherianSpace
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun a => (e a).source)
      (fun a => (e a).open_source) (fun x _ => mem_iUnion.mpr ⟨x, he x⟩)
    have hU : NoetherianSpace ↑(⋃ i : t, (e i).source) := by
      haveI : ∀ i : t, NoetherianSpace ↑((e i).source) := fun i => hnoeth i
      exact NoetherianSpace.iUnion _
    have hsurj : Function.Surjective (Subtype.val : ↑(⋃ i : t, (e i).source) → A) := by
      intro x
      have hx := ht (mem_univ x)
      simp only [mem_iUnion] at hx
      obtain ⟨i, hi, hxi⟩ := hx
      exact ⟨⟨x, mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩⟩, rfl⟩
    exact noetherianSpace_of_surjective _ continuous_subtype_val hsurj
