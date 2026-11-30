import OMAStatements.S_arxiv_2609_20071

open Finset OMA.S_arxiv_2609_20071

private theorem pair_budgets (t : ℕ) : t ≤ 1 + t.choose 2 ∧ 2*t ≤ 3 + t.choose 2 := by
  rcases t with _ | _ | _ | t
  · decide
  · decide
  · decide
  · rw [Nat.choose_succ_succ, Nat.choose_succ_succ (n := t + 1) (k := 1)]
    simp only [Nat.choose_one_right]
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20071.main := by
  classical
  let pairs := (univ : Finset (Fin 6)).powersetCard 2
  have hp : pairs.card = 15 := by unfold pairs; rw [card_powersetCard, card_univ, Fintype.card_fin]; decide
  constructor
  · intro m S h
    let rowPairs (i : Fin m) := (S i).powersetCard 2
    have hd : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint rowPairs := by
      intro i _ j _ hij
      apply disjoint_left.mpr
      intro t hi hj
      have hti := mem_powersetCard.mp hi
      have htj := mem_powersetCard.mp hj
      have hc := card_le_card (subset_inter hti.1 htj.1)
      have := h hij
      omega
    have hu : (univ.biUnion rowPairs) ⊆ pairs := by
      intro t ht
      obtain ⟨i, _, hti⟩ := mem_biUnion.mp ht
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hti).2⟩
    have total : (∑ i : Fin m, (S i).card.choose 2) ≤ 15 := by
      have hh := card_le_card hu
      rw [card_biUnion hd, hp] at hh
      simpa only [rowPairs, card_powersetCard] using hh
    have h₁ := sum_le_sum (s := (univ : Finset (Fin m))) fun i _ =>
      (pair_budgets (S i).card).1
    have h₂ := sum_le_sum (s := (univ : Finset (Fin m))) fun i _ =>
      (pair_budgets (S i).card).2
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_id, ← mul_sum] at h₁ h₂
    omega
  · intro q
    have hcard : Fintype.card ↥pairs = 15 := by simpa using hp
    let e : Fin 15 ≃ ↥pairs := (Fintype.equivFinOfCardEq hcard).symm
    let S : Fin (15 + q) → Finset (Fin 6) :=
      Fin.addCases (fun i => (e i).val) (fun _ => {0})
    have size (i : Fin 15) : (e i).val.card = 2 :=
      (mem_powersetCard.mp (e i).property).2
    refine ⟨S, ?_, ?_⟩
    · intro i j hij
      revert hij
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · intro hij
          simp only [S, Fin.addCases_left]
          by_contra! hb
          have hbi := card_le_card (inter_subset_left (s₁ := (e i).val) (s₂ := (e j).val))
          have hbj := card_le_card (inter_subset_right (s₁ := (e i).val) (s₂ := (e j).val))
          have hi : ((e i).val ∩ (e j).val).card = 2 := by rw [size i] at hbi; omega
          have ei : (e i).val ∩ (e j).val = (e i).val :=
            eq_of_subset_of_card_le inter_subset_left (by rw [hi, size i])
          have ej : (e i).val ∩ (e j).val = (e j).val :=
            eq_of_subset_of_card_le inter_subset_right (by rw [hi, size j])
          have same : i = j := e.injective (Subtype.ext (ei.symm.trans ej))
          exact hij (congrArg (Fin.castAdd q) same)
        · intro _
          simp only [S, Fin.addCases_left, Fin.addCases_right]
          exact (card_le_card inter_subset_right).trans (by simp)
      · intro _
        rw [show S (Fin.natAdd 15 i) = {0} by simp [S]]
        exact (card_le_card inter_subset_left).trans (by simp)
    · simp only [Fin.sum_univ_add, S, Fin.addCases_left, Fin.addCases_right, size,
        card_singleton, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      omega
