import OMAStatements.S_mo_72411
import Mathlib

/-- Erdős–Szekeres: a set of `C(a+b, a)` vertices contains an `(a+1)`-clique or a `(b+1)`-anticlique. -/
theorem OMA.ram72411 {V : Type} (G : SimpleGraph V) : ∀ (a b : ℕ) (S : Finset V),
    (a + b).choose a ≤ S.card →
    (∃ s, s ⊆ S ∧ G.IsNClique (a + 1) s) ∨ (∃ t, t ⊆ S ∧ Gᶜ.IsNClique (b + 1) t) := by
  classical
  intro a
  induction a with
  | zero =>
    intro b S hS
    rw [Nat.choose_zero_right] at hS
    obtain ⟨v, hv⟩ := Finset.card_pos.1 hS
    exact Or.inl ⟨{v}, Finset.singleton_subset_iff.2 hv, SimpleGraph.isNClique_one.2 ⟨v, rfl⟩⟩
  | succ a iha =>
    intro b
    induction b with
    | zero =>
      intro S hS
      rw [Nat.add_zero, Nat.choose_self] at hS
      obtain ⟨v, hv⟩ := Finset.card_pos.1 hS
      exact Or.inr ⟨{v}, Finset.singleton_subset_iff.2 hv, SimpleGraph.isNClique_one.2 ⟨v, rfl⟩⟩
    | succ b ihb =>
      intro S hS
      have hch : (a + 1 + (b + 1)).choose (a + 1)
          = (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
        have e0 : a + 1 + (b + 1) = (a + b + 1) + 1 := by ring
        have e1 : a + (b + 1) = a + b + 1 := by ring
        have e2 : a + 1 + b = a + b + 1 := by ring
        rw [e0, Nat.choose_succ_succ, e1, e2]
      have hpos : 0 < S.card := by
        have := Nat.choose_pos (show a ≤ a + (b + 1) by omega)
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.1 hpos
      have hNM : ((S.erase v).filter fun w => G.Adj v w).card
          + ((S.erase v).filter fun w => ¬ G.Adj v w).card = S.card - 1 := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      have hsubN : ((S.erase v).filter fun w => G.Adj v w) ⊆ S :=
        (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hsubM : ((S.erase v).filter fun w => ¬ G.Adj v w) ⊆ S :=
        (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      rcases le_or_gt ((a + (b + 1)).choose a) ((S.erase v).filter fun w => G.Adj v w).card
        with hN | hN
      · rcases iha (b + 1) _ hN with ⟨s, hs, hcl⟩ | ⟨t, ht, hcl⟩
        · refine Or.inl ⟨insert v s, Finset.insert_subset hv (hs.trans hsubN), hcl.insert ?_⟩
          intro w hw
          exact (Finset.mem_filter.1 (hs hw)).2
        · exact Or.inr ⟨t, ht.trans hsubN, hcl⟩
      · have hM : (a + 1 + b).choose (a + 1)
            ≤ ((S.erase v).filter fun w => ¬ G.Adj v w).card := by omega
        rcases ihb _ hM with ⟨s, hs, hcl⟩ | ⟨t, ht, hcl⟩
        · exact Or.inl ⟨s, hs.trans hsubM, hcl⟩
        · refine Or.inr ⟨insert v t, Finset.insert_subset hv (ht.trans hsubM), hcl.insert ?_⟩
          intro w hw
          have hmem := Finset.mem_filter.1 (ht hw)
          rw [SimpleGraph.compl_adj]
          exact ⟨fun h => (Finset.mem_erase.1 hmem.1).1 h.symm, hmem.2⟩

/-- There are at most `2 ^ C(n, 2)` graphs on `n` labelled vertices. -/
theorem OMA.cnt72411 (i j n : ℕ) : OMA.S_mo_72411.count i j n ≤ 2 ^ n.choose 2 := by
  classical
  unfold OMA.S_mo_72411.count
  refine (Set.ncard_le_card _).trans ?_
  have hinj : Function.Injective
      (fun G : SimpleGraph (Fin n) => {e : {e : Sym2 (Fin n) // ¬ e.IsDiag} | e.1 ∈ G.edgeSet}) := by
    intro G H h
    apply SimpleGraph.edgeSet_injective
    ext e
    constructor
    · intro he
      have hm : (⟨e, G.not_isDiag_of_mem_edgeSet he⟩ : {e : Sym2 (Fin n) // ¬ e.IsDiag})
          ∈ {e : {e : Sym2 (Fin n) // ¬ e.IsDiag} | e.1 ∈ G.edgeSet} := he
      have h' : {e : {e : Sym2 (Fin n) // ¬ e.IsDiag} | e.1 ∈ G.edgeSet}
          = {e : {e : Sym2 (Fin n) // ¬ e.IsDiag} | e.1 ∈ H.edgeSet} := h
      rw [h'] at hm
      exact hm
    · intro he
      have hm : (⟨e, H.not_isDiag_of_mem_edgeSet he⟩ : {e : Sym2 (Fin n) // ¬ e.IsDiag})
          ∈ {e : {e : Sym2 (Fin n) // ¬ e.IsDiag} | e.1 ∈ H.edgeSet} := he
      have h' : {e : {e : Sym2 (Fin n) // ¬ e.IsDiag} | e.1 ∈ G.edgeSet}
          = {e : {e : Sym2 (Fin n) // ¬ e.IsDiag} | e.1 ∈ H.edgeSet} := h
      rw [← h'] at hm
      exact hm
  refine (Nat.card_le_card_of_injective _ hinj).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_set]
  congr 1
  have h := Sym2.card_subtype_not_diag (α := Fin n)
  rw [Fintype.card_fin] at h
  convert h

theorem OMA.solution : type_of% @OMA.S_mo_72411.main := by
  intro i j R
  have hzero : ∀ n ≥ R, OMA.S_mo_72411.count i j n = 0 := by
    intro n hn
    unfold OMA.S_mo_72411.count
    have hempty : {G : SimpleGraph (Fin n) | (∃ s, G.IsNClique i s) ∧ G.CliqueFree (i + 1) ∧
        (∃ t, Gᶜ.IsNClique j t) ∧ Gᶜ.CliqueFree (j + 1)} = ∅ := by
      ext G
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h1, -, h2⟩
      have hc : (i + j).choose i ≤ (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact hn
      rcases OMA.ram72411 G i j Finset.univ hc with ⟨s, -, hs⟩ | ⟨t, -, ht⟩
      · exact h1 s hs
      · exact h2 t ht
    rw [hempty, Set.ncard_empty]
  refine ⟨hzero, ?_⟩
  have hR : 1 ≤ R := Nat.choose_pos (Nat.le_add_right i j)
  rw [tsum_eq_sum (s := Finset.range (R - 1)) (fun n hn => hzero (n + 1) (by
    have := Finset.mem_range.not.1 hn
    omega))]
  exact Finset.sum_le_sum fun n _ => OMA.cnt72411 i j (n + 1)
