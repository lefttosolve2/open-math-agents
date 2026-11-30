import OMAStatements.S_arxiv_1812_09396

open OMA.S_arxiv_1812_09396

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_09396.main := by
  classical
  intro V _ G u k hu hk hfeas
  let S := (Finset.univ : Finset V).erase u
  change tupleNumber G Finset.univ k = tupleNumber G S (k - 1) + 1
  have remove (D : Finset V) (hD : tupleDominates G Finset.univ k D) :
      ∃ E : Finset V, tupleDominates G S (k - 1) E ∧ E.card + 1 = D.card := by
    obtain ⟨_, hsize, hdom⟩ := hD
    obtain ⟨x, hx, hxu⟩ : ∃ x ∈ D, u ∈ D → x = u := by
      by_cases h : u ∈ D
      · exact ⟨u, h, fun _ => rfl⟩
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
        exact ⟨x, hx, fun h' => (h h').elim⟩
    have hcard := Finset.card_erase_add_one hx
    refine ⟨D.erase x, ⟨?_, by omega, ?_⟩, hcard⟩
    · intro v hv
      have hvu : v ≠ u := by
        intro h
        subst v
        obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hv
        exact hn (hxu hm).symm
      exact Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ _⟩
    · intro v _
      have hv := hdom v (Finset.mem_univ v)
      unfold hits at hv ⊢
      rw [Finset.filter_erase]
      have hcard := Finset.pred_card_le_card_erase
        (s := D.filter fun w => w = v ∨ G.Adj w v) (a := x)
      omega
  have add (E : Finset V) (hE : tupleDominates G S (k - 1) E) :
      ∃ D : Finset V, tupleDominates G Finset.univ k D ∧ D.card = E.card + 1 := by
    obtain ⟨hES, hsize, hdom⟩ := hE
    have hnu : u ∉ E := fun h => Finset.notMem_erase u _ (hES h)
    have hcard := Finset.card_insert_of_notMem hnu
    refine ⟨insert u E, ⟨Finset.subset_univ _, by omega, ?_⟩, hcard⟩
    intro v _
    by_cases h : v = u
    · subst v
      have hhit : hits G (insert u E) u = insert u E := by
        unfold hits
        apply Finset.filter_true_of_mem
        intro w _
        exact (hu w).elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
      rw [hhit, hcard]
      omega
    · have hv := hdom v (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
      unfold hits at hv ⊢
      rw [Finset.filter_insert, if_pos (hu v), Finset.card_insert_of_notMem]
      · omega
      · exact fun hm => hnu (Finset.mem_filter.mp hm).1
  let A := {n | ∃ D : Finset V, tupleDominates G Finset.univ k D ∧ D.card = n}
  let B := {n | ∃ E : Finset V, tupleDominates G S (k - 1) E ∧ E.card = n}
  change sInf A = sInf B + 1
  obtain ⟨D₀, hD₀⟩ := hfeas
  obtain ⟨E₀, hE₀, _⟩ := remove D₀ hD₀
  have hA : A.Nonempty := ⟨D₀.card, D₀, hD₀, rfl⟩
  have hB : B.Nonempty := ⟨E₀.card, E₀, hE₀, rfl⟩
  obtain ⟨D, hD, hDc⟩ := Nat.sInf_mem hA
  obtain ⟨E, hE, hEc⟩ := Nat.sInf_mem hB
  obtain ⟨E', hE', hEc'⟩ := remove D hD
  obtain ⟨D', hD', hDc'⟩ := add E hE
  have h1 := Nat.sInf_le (show E'.card ∈ B from ⟨E', hE', rfl⟩)
  have h2 := Nat.sInf_le (show D'.card ∈ A from ⟨D', hD', rfl⟩)
  omega
