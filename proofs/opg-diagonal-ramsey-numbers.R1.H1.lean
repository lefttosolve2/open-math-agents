import OMAReductions.R_opg_diagonal_ramsey_numbers_R1

-- Step opg-diagonal-ramsey-numbers.R1.H1: hypothesis H1 of reduction opg-diagonal-ramsey-numbers.R1
-- Credit: @ryanchard
-- The Cauchy hypothesis makes log R(k) / k converge to some l; since R(k) > 0 for k ≥ 1
-- (finiteness via the Erdos-Szekeres bound, proved below), R(k)^(1/k) = exp(log R(k) / k) tends to exp l.

open Filter Topology SimpleGraph OMA.S_opg_diagonal_ramsey_numbers

/-- Erdos-Szekeres: among choose (s + t) s vertices there is an s-clique or an
independent t-set. (Written here directly; the same argument appears as
`Combinatorics.Diagonal.hasRamseyProperty_choose` in the formal-conjectures library.) -/
lemma OMA.opgRamseyH1.es {α : Type*} (G : SimpleGraph α) : ∀ (s t : ℕ) (V : Finset α),
    (s + t).choose s ≤ V.card →
      (∃ S ⊆ V, S.card = s ∧ (S : Set α).Pairwise G.Adj) ∨
      (∃ S ⊆ V, S.card = t ∧ (S : Set α).Pairwise (fun a b => ¬ G.Adj a b)) := by
  classical
  intro s
  induction s with
  | zero => intro t V _; left; exact ⟨∅, by simp, by simp, by simp⟩
  | succ s ihs =>
    intro t
    induction t with
    | zero => intro V _; right; exact ⟨∅, by simp, by simp, by simp⟩
    | succ t iht =>
      intro V hV
      have hpos : 0 < V.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) hV
      obtain ⟨v, hv⟩ := Finset.card_pos.1 hpos
      have hAB : ((V.erase v).filter (G.Adj v)).card
          + ((V.erase v).filter (fun w => ¬ G.Adj v w)).card = V.card - 1 := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      have hch : (s + 1 + (t + 1)).choose (s + 1)
          = (s + (t + 1)).choose s + (s + 1 + t).choose (s + 1) := by
        rw [show s + 1 + (t + 1) = (s + 1 + t) + 1 by omega, Nat.choose_succ_succ,
          show s + (t + 1) = s + 1 + t by omega]
      have hsub : ∀ (P : α → Prop) [DecidablePred P], (V.erase v).filter P ⊆ V :=
        fun P _ => (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hvn : ∀ (P : α → Prop) [DecidablePred P], v ∉ (V.erase v).filter P := by
        intro P _ h
        simp at h
      rcases (by omega : (s + (t + 1)).choose s ≤ ((V.erase v).filter (G.Adj v)).card ∨
          (s + 1 + t).choose (s + 1) ≤ ((V.erase v).filter (fun w => ¬ G.Adj v w)).card)
        with hA | hB
      · rcases ihs (t + 1) _ hA with ⟨S, hSA, hS, hSp⟩ | ⟨S, hSA, hS, hSp⟩
        · left
          have hvS : v ∉ S := fun h => hvn _ (hSA h)
          refine ⟨insert v S, ?_, by rw [Finset.card_insert_of_notMem hvS, hS], ?_⟩
          · intro x hx
            rw [Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact hv
            · exact hsub _ (hSA hx)
          · rw [Finset.coe_insert, Set.pairwise_insert]
            refine ⟨hSp, fun b hb _ => ?_⟩
            have h1 := (Finset.mem_filter.1 (hSA hb)).2
            exact ⟨h1, h1.symm⟩
        · right
          exact ⟨S, hSA.trans (hsub _), hS, hSp⟩
      · rcases iht _ hB with ⟨S, hSA, hS, hSp⟩ | ⟨S, hSA, hS, hSp⟩
        · left
          exact ⟨S, hSA.trans (hsub _), hS, hSp⟩
        · right
          have hvS : v ∉ S := fun h => hvn _ (hSA h)
          refine ⟨insert v S, ?_, by rw [Finset.card_insert_of_notMem hvS, hS], ?_⟩
          · intro x hx
            rw [Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact hv
            · exact hsub _ (hSA hx)
          · rw [Finset.coe_insert, Set.pairwise_insert]
            refine ⟨hSp, fun b hb _ => ?_⟩
            have h1 := (Finset.mem_filter.1 (hSA hb)).2
            exact ⟨h1, fun h2 => h1 h2.symm⟩

lemma OMA.opgRamseyH1.mem (k : ℕ) (C : SimpleGraph (Fin ((k + k).choose k))) :
    (⊤ : SimpleGraph (Fin k)).IsContained C ∨ (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ := by
  rcases OMA.opgRamseyH1.es C k k Finset.univ (by simp) with
    ⟨S, -, hS, hp⟩ | ⟨S, -, hS, hp⟩
  · left
    refine (not_cliqueFree_iff_top_isContained k).1 ?_
    intro hfree
    exact hfree S ((isNClique_iff _).2 ⟨hp, hS⟩)
  · right
    refine (not_cliqueFree_iff_top_isContained k).1 ?_
    intro hfree
    refine hfree S ((isNClique_iff _).2 ⟨?_, hS⟩)
    intro a ha b hb hab
    rw [compl_adj]
    exact ⟨hab, hp ha hb hab⟩

lemma OMA.opgRamseyH1.pos (k : ℕ) (hk : 1 ≤ k) : 0 < diagonalRamsey k := by
  have hne : Set.Nonempty {N : ℕ | ∀ C : SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin k)).IsContained C ∨ (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ} :=
    ⟨_, fun C => OMA.opgRamseyH1.mem k C⟩
  rcases Nat.eq_zero_or_pos (diagonalRamsey k) with h0 | h0
  · exfalso
    have hm := Nat.sInf_mem hne
    unfold diagonalRamsey at h0
    rw [h0] at hm
    have hfree : ∀ G : SimpleGraph (Fin 0), G.CliqueFree k := by
      intro G t ht
      have h1 := ht.card_eq
      rw [Finset.eq_empty_of_isEmpty t, Finset.card_empty] at h1
      omega
    rcases hm ⊥ with h | h
    · exact h.not_cliqueFree (hfree _)
    · exact h.not_cliqueFree (hfree _)
  · exact h0

theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R1.H1 := by
  intro h
  have hc : CauchySeq (fun k : ℕ => Real.log (diagonalRamsey k : ℝ) / (k : ℝ)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h m
    exact ⟨N, fun j hj k hk => by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hN j k hj hk) hm⟩
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨Real.exp l, ?_⟩
  refine ((Real.continuous_exp.tendsto l).comp hl).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hp : (0 : ℝ) < diagonalRamsey k := by exact_mod_cast OMA.opgRamseyH1.pos k hk
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hp]
  congr 1
  ring
