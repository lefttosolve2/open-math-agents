import OMAStatements.S_mo_72411

open OMA.S_mo_72411

private theorem binomialRamsey {α : Type} (G : SimpleGraph α) (i j : ℕ)
    (S : Finset α) (hS : (i + j).choose i ≤ S.card) :
    (∃ s ⊆ S, G.IsNClique (i + 1) s) ∨
      ∃ t ⊆ S, Gᶜ.IsNClique (j + 1) t := by
  classical
  induction i generalizing j S with
  | zero =>
    have h : S.Nonempty := Finset.card_pos.mp (by simpa using hS)
    obtain ⟨a, ha⟩ := h
    exact Or.inl ⟨{a}, Finset.singleton_subset_iff.mpr ha, by simp⟩
  | succ i ih =>
    induction j generalizing S with
    | zero =>
      have h : S.Nonempty := Finset.card_pos.mp (by simpa using hS)
      obtain ⟨a, ha⟩ := h
      exact Or.inr ⟨{a}, Finset.singleton_subset_iff.mpr ha, by simp⟩
    | succ j jh =>
      have hc : (i + 1 + (j + 1)).choose (i + 1) =
          (i + (j + 1)).choose i + (i + 1 + j).choose (i + 1) := by
        rw [show i + 1 + (j + 1) = (i + j + 1) + 1 by omega, Nat.choose_succ_succ']
        congr 1 <;> congr 1 <;> omega
      have hnon : S.Nonempty := Finset.card_pos.mp
        ((Nat.choose_pos (by omega : i + 1 ≤ i + 1 + (j + 1))).trans_le hS)
      obtain ⟨a, ha⟩ := hnon
      let U := (S.erase a).filter fun b => G.Adj a b
      let V := (S.erase a).filter fun b => ¬G.Adj a b
      have hsum : U.card + V.card = S.card - 1 := by
        rw [← Finset.card_erase_of_mem ha]
        exact Finset.card_filter_add_card_filter_not (s := S.erase a) _
      have hU : U ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hV : V ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      by_cases hu : (i + (j + 1)).choose i ≤ U.card
      · rcases ih (j + 1) U hu with ⟨s, hs, hcl⟩ | ⟨t, ht, hcl⟩
        · exact Or.inl ⟨insert a s, Finset.insert_subset ha (hs.trans hU),
            hcl.insert (fun b hb => (Finset.mem_filter.mp (hs hb)).2)⟩
        · exact Or.inr ⟨t, ht.trans hU, hcl⟩
      · have hv : (i + 1 + j).choose (i + 1) ≤ V.card := by omega
        rcases jh V hv with ⟨s, hs, hcl⟩ | ⟨t, ht, hcl⟩
        · exact Or.inl ⟨s, hs.trans hV, hcl⟩
        · refine Or.inr ⟨insert a t, Finset.insert_subset ha (ht.trans hV), hcl.insert ?_⟩
          intro b hb
          obtain ⟨hb', hn⟩ := Finset.mem_filter.mp (ht hb)
          exact ⟨(Finset.ne_of_mem_erase hb').symm, hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_72411.main := by
  classical
  intro i j
  let R := (i + j).choose i
  have hz (n : ℕ) (hn : R ≤ n) : count i j n = 0 := by
    unfold count
    have he : {G : SimpleGraph (Fin n) |
        (∃ s, G.IsNClique i s) ∧ G.CliqueFree (i + 1) ∧
          (∃ t, Gᶜ.IsNClique j t) ∧ Gᶜ.CliqueFree (j + 1)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro G hG
      have hn' : R ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hn
      rcases binomialRamsey G i j Finset.univ hn' with ⟨s, _, h⟩ | ⟨t, _, h⟩
      · exact h.not_cliqueFree hG.2.1
      · exact h.not_cliqueFree hG.2.2.2
    rw [he, Set.ncard_empty]
  have hc (n : ℕ) : count i j n ≤ 2 ^ n.choose 2 := by
    let topEdges := (⊤ : SimpleGraph (Fin n)).edgeFinset
    let enc (G : SimpleGraph (Fin n)) : topEdges.powerset :=
      ⟨G.edgeFinset, Finset.mem_powerset.mpr (SimpleGraph.edgeFinset_mono le_top)⟩
    have hinj : Function.Injective enc := by
      intro G H h
      apply SimpleGraph.edgeSet_injective
      have h' : G.edgeFinset = H.edgeFinset := congrArg Subtype.val h
      simpa using congrArg (fun s : Finset (Sym2 (Fin n)) => (↑s : Set (Sym2 (Fin n)))) h'
    calc
      count i j n ≤ Fintype.card (SimpleGraph (Fin n)) := by
        rw [← Nat.card_eq_fintype_card]
        exact Set.ncard_le_card _
      _ ≤ Fintype.card (topEdges.powerset : Finset _) := Fintype.card_le_of_injective enc hinj
      _ = 2 ^ n.choose 2 := by
        rw [Fintype.card_coe, Finset.card_powerset]
        have ht : topEdges.card = n.choose 2 := by
          simpa only [Fintype.card_fin] using
            (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))
        rw [ht]
  refine ⟨hz, ?_⟩
  rw [tsum_eq_sum (s := Finset.range (R - 1)) (fun n hn => hz (n + 1) (by
    simp only [Finset.mem_range, not_lt] at hn
    omega))]
  exact Finset.sum_le_sum fun n _ => hc (n + 1)
