import OMAStatements.S_mo_315352

open OMA.S_mo_315352

private theorem bySum_spec (xs : List ℤ) :
    (bySum xs).Perm (xs.sublists.map fun ys => (ys.sum, ys)) ∧
    (bySum xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs with
  | nil => simp [bySum]
  | cons a xs ih =>
    obtain ⟨hp, hs⟩ := ih
    let push (v : ℤ × List ℤ) := (a + v.1, a :: v.2)
    let mark (ys : List ℤ) := (ys.sum, ys)
    change (List.merge (bySum xs) ((bySum xs).map push) _).Perm
      ((a :: xs).sublists.map mark) ∧ _
    constructor
    · refine List.Perm.trans (List.merge_perm_append _) ?_
      apply (hp.append (hp.map push)).trans
      have h := (List.sublists_cons_perm_append a xs).map mark
      simpa [List.map_map, Function.comp_def, mark, push] using h.symm
    · apply List.Pairwise.merge hs
      exact List.pairwise_map.mpr (hs.imp fun h => by simpa [add_comm a] using add_le_add_left h a)

theorem OMA.solution : type_of% @OMA.S_mo_315352.main := by
  intro xs
  obtain ⟨hp, hs⟩ := bySum_spec xs
  have hsum (v : ℤ × List ℤ) (hv : v ∈ bySum xs) : v.1 = v.2.sum := by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hv)
    rfl
  constructor
  · simpa [selections, List.map_map, Function.comp_def] using
      (hp.map Prod.snd).filter (fun ys => ys ≠ [])
  · unfold selections
    apply List.Pairwise.filter
    apply List.pairwise_map.mpr
    exact hs.imp_of_mem fun hu hv h => by rwa [← hsum _ hu, ← hsum _ hv]
