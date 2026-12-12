import FormalConjectures.Paper.DegreeSequencesTriangleFree

/- The first proof is credited to DarkWingMcQuack.
This shortening keeps the block graph (adjacency as one `if`, default `symm`/`loopless`), reads the degree
multiplicities straight off the degree sequence, and gets the minimum degree through `Iso.minDegree_eq`. -/

open SimpleGraph Finset Fintype

def OMA.B (n : ℕ) : SimpleGraph ((Fin 4 × Fin n) ⊕ (Fin 4 × Fin n)) where
  Adj
    | .inl u, .inr v | .inr v, .inl u => if u.1 = v.1 then u.2.rev ≤ v.2 else 1 < u.1 ∨ v.1 = 3
    | _, _ => False

theorem OMA.solution : type_of% @SimpleGraph.lemma3 := by
  classical
  intro n hn
  let e : Fin (8 * n) ≃ (Fin 4 × Fin n) ⊕ (Fin 4 × Fin n) := equivOfCardEq (by simp; omega)
  have hd (x) : (OMA.B n).degree x =
      Sum.elim (fun p => ![1, 1, 3, 3] p.1 * n + p.2 + 1) (fun p => ![2, 2, 1, 3] p.1 * n + p.2 + 1) x := by
    rw [← Nat.cast_id (degree _ _), degree_eq_sum_if_adj, sum_sum_type]
    rcases x with ⟨b, i⟩ | ⟨b, i⟩ <;> simp only [sum_prod_type] <;>
      have h (j : Fin n) : j.rev ≤ i ↔ i.rev ≤ j := Fin.rev_le_iff <;>
      fin_cases b <;> simp [Fin.sum_univ_four, OMA.B, h, filter_le_eq_Ici, Fin.card_Ici, Fin.val_rev] <;> omega
  have hint (d base : ℕ) : (∑ i : Fin n, if d = base + (i : ℕ) + 1 then 1 else 0) =
      if base < d ∧ d ≤ base + n then 1 else 0 := by
    rw [Fintype.sum_ite_eq_ite_exists _ fun i j hi hj => Fin.ext (by omega)]
    congr 1; exact propext ⟨fun ⟨i, hi⟩ => by have := i.isLt; omega,
      fun h => ⟨⟨d - base - 1, by omega⟩, by dsimp; omega⟩⟩
  have hc (d) : (degreeSequence ((OMA.B n).comap e)).count d = ∑ y, if d = (OMA.B n).degree y then 1 else 0 := by
    simp only [degreeSequence, ← Multiset.coe_count, Multiset.sort_eq, Multiset.count_map, ← filter_val, card_val, card_filter]
    exact Fintype.sum_equiv e _ _ fun v => by rw [← (Iso.comap e _).degree_eq v]; rfl
  simp only [↓sum_sum_type, ↓sum_prod_type, ↓Fin.sum_univ_four, hd, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, hint] at hc
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨(OMA.B n).comap e, inferInstance, .of_hom (G' := OMA.B n) ⟨e, id⟩ ⟨.mk (Sum.elim 0 1) fun {u v} h => by
    cases u <;> cases v <;> simp [OMA.B] at h ⊢⟩, ?_, ?_⟩
  · rw [(Iso.comap e _).minDegree_eq]
    exact le_antisymm ((minDegree_le_degree _ (.inl (0, 0))).trans (by simp [hd]))
      (le_minDegree_of_forall_le_degree _ _ fun v => by rcases v with ⟨b, i⟩ | ⟨b, i⟩ <;> fin_cases b <;> simp [hd] <;> omega)
  · simp only [degreeSequenceMultiplicity]
    rw [List.max?_eq_some_iff.mpr ⟨List.mem_map.mpr ⟨n + 1, List.count_pos_iff.mp ?_, ?_⟩,
      List.forall_mem_map.mpr fun a _ => ?_⟩]
    · rfl
    all_goals rw [hc]; split_ifs <;> omega
