import OMAStatements.S_arxiv_2302_04976

namespace OMA.P_arxiv_2302_04976

open OMA.S_arxiv_2302_04976

theorem solution : type_of% @OMA.S_arxiv_2302_04976.main := by
  intro n R P hR hP hR_asym hP_tot hRP
  -- Define a strict partial order S on Fin n:
  -- S i j ↔ (P i j ∧ ¬ P j i) ∨ (P i j ∧ P j i ∧ R i j)
  -- Wait: S is a strict partial order!
  -- 1. Irreflexive: ¬ P i i!
  -- 2. Transitive: if S i j and S j k:
  --    - Note P i j and P j k!
  --    - Can i = k? If i = k, then P i j ∧ P j i, so BOTH (i, j) and (j, i) are in the second clause,
  --      giving R i j ∧ R j i, contradicting hR_asym!
  --    - So i ≠ k! By hP.2, P i k!
  --    - If ¬ P k i: then S i k holds (first clause)!
  --    - If P k i: can ¬ P j i? If ¬ P j i, then from P j k and P k i (with j ≠ i since ¬ P j i, wait j = i impossible since P i j),
  --      by hP.2, P j i, contradiction! Similarly P k j holds!
  --      So BOTH (i, j) and (j, k) must be in the second clause, giving R i j and R j k, so by hR.2, R i k, hence S i k!
  -- 3. R i j → S i j (since R i j → P i j, and either ¬ P j i or P j i)!
  -- 4. Any linear extension L of S satisfies L i j → P i j!
  --    (Because if L i j and ¬ P i j, then i ≠ j so P j i by hP_tot, so P j i ∧ ¬ P i j ⇒ S j i ⇒ L j i, contradicting L i j!)
  -- OH!! THAT IS SO INSANELY CLEAN!!
  let S : Fin n → Fin n → Prop := fun i j =>
    (P i j ∧ ¬ P j i) ∨ (P i j ∧ P j i ∧ R i j)
  have hS_irrefl : ∀ i, ¬ S i i := by
    intro i h
    rcases h with ⟨h1, _⟩ | ⟨h1, _, _⟩ <;> exact hP.1 i h1
  have hS_trans : ∀ i j k, S i j → S j k → S i k := by
    intro i j k hij hjk
    have hPij : P i j := hij.elim (fun h => h.1) (fun h => h.1)
    have hPjk : P j k := hjk.elim (fun h => h.1) (fun h => h.1)
    have hik : i ≠ k := by
      intro heq
      subst heq
      rcases hij with ⟨_, hnj⟩ | ⟨_, _, hRij⟩
      · exact hnj hPjk
      · rcases hjk with ⟨_, hni⟩ | ⟨_, _, hRji⟩
        · exact hni hPij
        · exact hR_asym hRij hRji
    have hPik : P i k := hP.2 hik hPij hPjk
    by_cases hPki : P k i
    · right
      have hji : j ≠ i := fun h => hP.1 i (h ▸ hPij)
      have hkj : k ≠ j := fun h => hP.1 j (h ▸ hPjk)
      have hPji : P j i := hP.2 hji hPjk hPki
      have hPkj : P k j := hP.2 hkj hPki hPij
      have hRij : R i j := hij.elim (fun h => absurd hPji h.2) (fun h => h.2.2)
      have hRjk : R j k := hjk.elim (fun h => absurd hPkj h.2) (fun h => h.2.2)
      exact ⟨hPik, hPki, hR.2 hik hRij hRjk⟩
    · exact Or.inl ⟨hPik, hPki⟩
  -- Extend reflexive closure of S to a total order r on Fin n using extend_partialOrder!
  let poLe : Fin n → Fin n → Prop := fun i j => i = j ∨ S i j
  have hpo : IsPartialOrder (Fin n) poLe :=
    { refl := fun _ => Or.inl rfl
      trans := fun a b c hab hbc => by
        rcases hab with rfl | hab
        · exact hbc
        · rcases hbc with rfl | hbc
          · exact Or.inr hab
          · exact Or.inr (hS_trans a b c hab hbc)
      antisymm := fun a b hab hba => by
        rcases hab with rfl | hab
        · rfl
        · rcases hba with rfl | hba
          · rfl
          · exact absurd (hS_trans a b a hab hba) (hS_irrefl a) }
  obtain ⟨r, hlin, hsub⟩ := @extend_partialOrder (Fin n) poLe hpo
  classical
  -- Map i ↦ |{j : Fin n | r j i ∧ j ≠ i}| : Fin n!
  let rank : Fin n → Fin n := fun i =>
    ⟨(Finset.univ.filter (fun j : Fin n => r j i ∧ j ≠ i)).card, by
      have hsub_erase : Finset.univ.filter (fun j : Fin n => r j i ∧ j ≠ i) ⊆ Finset.univ.erase i := by
        intro j hj
        rw [Finset.mem_erase]
        exact ⟨(Finset.mem_filter.mp hj).2.2, Finset.mem_univ j⟩
      have hle := Finset.card_le_card hsub_erase
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
      have hpos : 0 < n := Fin.pos i
      omega⟩
  have hrank_lt : ∀ i j : Fin n, r i j → i ≠ j → rank i < rank j := by
    intro i j hrij hne
    change (Finset.univ.filter (fun k : Fin n => r k i ∧ k ≠ i)).card <
      (Finset.univ.filter (fun k : Fin n => r k j ∧ k ≠ j)).card
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ k, hlin.trans k i j hk.2.1 hrij, ?_⟩
      intro hkj
      subst hkj
      exact hk.2.2 (hlin.antisymm k i hk.2.1 hrij)
    · intro heq
      have hi_mem : i ∈ Finset.univ.filter (fun k : Fin n => r k j ∧ k ≠ j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrij, hne⟩
      rw [← heq, Finset.mem_filter] at hi_mem
      exact hi_mem.2.2 rfl
  have hrank_inj : Function.Injective rank := by
    intro i j hij
    by_contra hne
    rcases hlin.total i j with h1 | h2
    · exact (hrank_lt i j h1 hne).ne hij
    · exact (hrank_lt j i h2 (Ne.symm hne)).ne hij.symm
  let w : Equiv.Perm (Fin n) := Equiv.ofBijective rank (Finite.injective_iff_bijective.mp hrank_inj)
  refine ⟨w, ?_, ?_⟩
  · intro i j hRij
    have hSij : S i j := by
      by_cases hPji : P j i
      · exact Or.inr ⟨hRP hRij, hPji, hRij⟩
      · exact Or.inl ⟨hRP hRij, hPji⟩
    have hne : i ≠ j := fun h => hR.1 i (h ▸ hRij)
    exact hrank_lt i j (hsub i j (Or.inr hSij)) hne
  · intro i j hlt
    have hne : i ≠ j := fun h => lt_irrefl _ (h ▸ hlt)
    by_contra hnotP
    have hPji : P j i := (hP_tot hne).resolve_left hnotP
    have hSji : S j i := Or.inl ⟨hPji, hnotP⟩
    have hlt' : w j < w i := hrank_lt j i (hsub j i (Or.inr hSji)) (Ne.symm hne)
    exact lt_asymm hlt hlt'

end OMA.P_arxiv_2302_04976

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976.main :=
  OMA.P_arxiv_2302_04976.solution
