import OMAStatements.S_mo_72411
import Mathlib

namespace OMA.X_mo_72411
open Classical

lemma ramsey {V : Type} (G : SimpleGraph V) : ∀ (i j : ℕ) (s : Finset V),
    (i + j).choose i ≤ s.card →
      (∃ t ⊆ s, G.IsNClique (i + 1) t) ∨ (∃ t ⊆ s, Gᶜ.IsNClique (j + 1) t) := by
  intro i
  induction i with
  | zero =>
    intro j s hs
    simp only [Nat.choose_zero_right] at hs
    obtain ⟨v, hv⟩ := (Finset.card_pos (s := s)).1 (by omega)
    exact Or.inl ⟨{v}, by simpa using hv, SimpleGraph.isNClique_singleton.2 rfl⟩
  | succ i ihi =>
    intro j
    induction j with
    | zero =>
      intro s hs
      simp only [Nat.add_zero, Nat.choose_self] at hs
      obtain ⟨v, hv⟩ := (Finset.card_pos (s := s)).1 (by omega)
      exact Or.inr ⟨{v}, by simpa using hv, SimpleGraph.isNClique_singleton.2 rfl⟩
    | succ j ihj =>
      intro s hs
      have hpas : (i + 1 + (j + 1)).choose (i + 1) =
          (i + (j + 1)).choose i + (i + 1 + j).choose (i + 1) := by
        rw [show i + 1 + (j + 1) = (i + j + 1) + 1 by ring, Nat.choose_succ_succ]
        congr 2 <;> ring
      have hpos1 : 0 < (i + (j + 1)).choose i := Nat.choose_pos (by omega)
      obtain ⟨v, hv⟩ := (Finset.card_pos (s := s)).1 (by omega)
      set N := (s.erase v).filter (fun w => G.Adj v w) with hN
      set M := (s.erase v).filter (fun w => ¬ G.Adj v w) with hM
      have hcard : N.card + M.card = s.card - 1 := by
        rw [hN, hM, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      have hNs : N ⊆ s := fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.1 hw).1
      have hMs : M ⊆ s := fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.1 hw).1
      have hvN : v ∉ N := fun h => by simp [hN] at h
      have hvM : v ∉ M := fun h => by simp [hM] at h
      by_cases hc : (i + (j + 1)).choose i ≤ N.card
      · rcases ihi (j + 1) N hc with ⟨t, ht, hcl⟩ | ⟨t, ht, hcl⟩
        · left
          refine ⟨insert v t, Finset.insert_subset hv (ht.trans hNs), ?_⟩
          refine hcl.insert fun b hb => ?_
          exact (Finset.mem_filter.1 (ht hb)).2
        · exact Or.inr ⟨t, ht.trans hNs, hcl⟩
      · have hc2 : (i + 1 + j).choose (i + 1) ≤ M.card := by omega
        rcases ihj M hc2 with ⟨t, ht, hcl⟩ | ⟨t, ht, hcl⟩
        · exact Or.inl ⟨t, ht.trans hMs, hcl⟩
        · right
          refine ⟨insert v t, Finset.insert_subset hv (ht.trans hMs), ?_⟩
          refine hcl.insert fun b hb => ?_
          have hbM := ht hb
          rw [SimpleGraph.compl_adj]
          refine ⟨fun h => hvM (h ▸ hbM), (Finset.mem_filter.1 hbM).2⟩

lemma count_zero (i j n : ℕ) (hn : (i + j).choose i ≤ n) : OMA.S_mo_72411.count i j n = 0 := by
  unfold OMA.S_mo_72411.count
  rw [Set.ncard_eq_zero]
  ext G
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, h1, -, h2⟩
  rcases ramsey G i j Finset.univ (by simpa using hn) with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
  · exact ht.not_cliqueFree h1
  · exact ht.not_cliqueFree h2

lemma count_le (i j k : ℕ) : OMA.S_mo_72411.count i j k ≤ 2 ^ k.choose 2 := by
  unfold OMA.S_mo_72411.count
  set T : Finset (Finset (Sym2 (Fin k))) := (⊤ : SimpleGraph (Fin k)).edgeFinset.powerset
  calc _ ≤ (T : Set (Finset (Sym2 (Fin k)))).ncard := by
        refine Set.ncard_le_ncard_of_injOn (fun G => G.edgeFinset) ?_ ?_ (Finset.finite_toSet T)
        · intro G _
          simp only [T, Finset.mem_coe, Finset.mem_powerset]
          exact SimpleGraph.edgeFinset_mono le_top
        · intro G _ H _ h
          exact SimpleGraph.edgeFinset_inj.1 h
    _ = 2 ^ k.choose 2 := by
        rw [Set.ncard_coe_finset, Finset.card_powerset,
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

end OMA.X_mo_72411

theorem OMA.solution : type_of% @OMA.S_mo_72411.main := by
  intro i j
  refine ⟨fun n hn => OMA.X_mo_72411.count_zero i j n hn, ?_⟩
  rw [tsum_eq_sum (s := Finset.range ((i + j).choose i - 1))]
  · exact Finset.sum_le_sum fun n _ => OMA.X_mo_72411.count_le i j (n + 1)
  · intro n hn
    rw [Finset.mem_range] at hn
    exact OMA.X_mo_72411.count_zero i j (n + 1) (by omega)
