import OMAStatements.S_mo_326936

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_326936.main := by
  classical
  intro V _ _ G _ w
  let N := Finset.univ.sup fun x => w x + ∑ u ∈ G.neighborFinset x, w u
  have fill (s : Finset V) : ∃ c : V → Finset ℕ,
      (∀ v, (c v).card = if v ∈ s then w v else 0) ∧
      (∀ u v, G.Adj u v → Disjoint (c u) (c v)) ∧ ∀ v, c v ⊆ range N := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅,by simp,by simp,by simp⟩
    | @insert x s hx ih =>
      obtain ⟨c,hc,hdis,hsub⟩ := ih
      let used := (G.neighborFinset x).biUnion c
      have used_le : used.card ≤ ∑ v ∈ G.neighborFinset x, w v := by
        apply Finset.card_biUnion_le.trans
        exact sum_le_sum fun v _ => by rw [hc]; split <;> omega
      have bound : w x + ∑ v ∈ G.neighborFinset x, w v ≤ N :=
        Finset.le_sup (f := fun x => w x + ∑ u ∈ G.neighborFinset x, w u) (mem_univ x)
      have hcard := Finset.card_le_card_sdiff_add_card (s := range N) (t := used)
      rw [card_range] at hcard
      obtain ⟨a,ha,hsize⟩ := Finset.exists_subset_card_eq (show w x ≤ ((range N) \ used).card by omega)
      have dis (v) (hv : G.Adj x v) : Disjoint a (c v) := by
        apply Finset.disjoint_left.mpr
        intro t ht ht'
        exact (mem_sdiff.mp (ha ht)).2 (mem_biUnion.mpr ⟨v,(G.mem_neighborFinset x v).mpr hv,ht'⟩)
      refine ⟨Function.update c x a,?_,?_,?_⟩
      · intro v
        by_cases h : v=x <;> simp [Function.update,h,hsize,hc]
      · intro u v huv
        by_cases hu : u=x
        · subst u
          simpa [Function.update,huv.ne.symm] using dis v huv
        by_cases hv : v=x
        · subst v
          simpa [Function.update,hu] using (dis u huv.symm).symm
        simpa [Function.update,hu,hv] using hdis u v huv
      · intro v
        by_cases h : v=x
        · subst v
          simpa using ha.trans Finset.sdiff_subset
        simpa [Function.update,h] using hsub v
  simpa [N] using fill univ
