import OMAStatements.S_mo_129961

open OMA.S_mo_129961

namespace OMA.P_mo_129961

private lemma capped {E : Type} [DecidableEq E] (r : ℕ) :
    FiniteMatroidOracle (fun I : Finset E => I.card ≤ r) := by
  refine ⟨by simp, fun I J h hJ => (Finset.card_le_card h).trans hJ, ?_⟩
  intro I J _ hJ hc
  obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨e, heJ, heI, ?_⟩
  change (insert e I).card ≤ r
  rw [Finset.card_insert_of_notMem heI]
  omega

private lemma withColoop {E : Type} [DecidableEq E] (x : E) (k : ℕ) :
    FiniteMatroidOracle
      (fun I : Finset E => I.card ≤ k ∨ (I.card = k+1 ∧ x ∈ I)) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro I J h hJ
    have hcard := Finset.card_le_card h
    rcases hJ with hJ | ⟨hJ, hx⟩
    · exact Or.inl (hcard.trans hJ)
    · by_cases hi : I.card ≤ k
      · exact Or.inl hi
      · have he : I = J := Finset.eq_of_subset_of_card_le h (by omega)
        exact Or.inr ⟨by omega, he.symm ▸ hx⟩
  · intro I J hI hJ hc
    have hj : J.card ≤ k+1 := by rcases hJ with h | ⟨h, _⟩ <;> omega
    obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    by_cases hs : I.card < k
    · exact ⟨e, heJ, heI, Or.inl (by rw [Finset.card_insert_of_notMem heI]; omega)⟩
    · by_cases hx : x ∈ I
      · exact ⟨e, heJ, heI, Or.inr
          ⟨by rw [Finset.card_insert_of_notMem heI]; omega, Finset.mem_insert_of_mem hx⟩⟩
      · have hxJ : x ∈ J := by
          rcases hJ with hJ | hJ
          · omega
          · exact hJ.2
        exact ⟨x, hxJ, hx, Or.inr
          ⟨by rw [Finset.card_insert_of_notMem hx]; omega, Finset.mem_insert_self _ _⟩⟩

private lemma missingBase {E : Type} [DecidableEq E] {r : ℕ} {B : Finset E}
    (hr : 0 < r) (hB : B.card = r) :
    FiniteMatroidOracle (fun I : Finset E => I.card ≤ r ∧ I ≠ B) := by
  refine ⟨⟨by simp, fun h => by simp [← h] at hB; omega⟩, ?_, ?_⟩
  · intro I J h hJ
    refine ⟨(Finset.card_le_card h).trans hJ.1, ?_⟩
    intro he
    subst I
    exact hJ.2 (Finset.eq_of_subset_of_card_le h (by omega)).symm
  · intro I J hI hJ hc
    obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    have hecard : (insert e I).card ≤ r := by rw [Finset.card_insert_of_notMem heI]; omega
    by_cases he : insert e I = B
    · have hJB : ¬ J ⊆ B :=
        fun h => hJ.2 (Finset.eq_of_subset_of_card_le h (by
          rw [← he, Finset.card_insert_of_notMem heI]; omega))
      obtain ⟨f, hfJ, hfB⟩ := Finset.not_subset.mp hJB
      have hfI : f ∉ I := fun hf => hfB (he ▸ Finset.mem_insert_of_mem hf)
      exact ⟨f, hfJ, hfI, ⟨by rw [Finset.card_insert_of_notMem hfI]; omega,
        fun h => hfB (h ▸ Finset.mem_insert_self _ _)⟩⟩
    · exact ⟨e, heJ, heI, hecard, he⟩

end OMA.P_mo_129961

theorem OMA.solution : type_of% @OMA.S_mo_129961.main := by
  intro E _ _ x k
  let P (I : Finset E) := I.card ≤ k+1
  let Q (I : Finset E) := I.card ≤ k ∨ (I.card = k+1 ∧ x ∈ I)
  refine ⟨P, Q, OMA.P_mo_129961.capped _, OMA.P_mo_129961.withColoop _ _, ?_, ?_⟩
  · intro I _ hQ hm
    by_contra hx
    have hI : I.card ≤ k := hQ.resolve_right (fun h => hx h.2)
    have hc := Finset.card_insert_of_notMem hx
    have hp : P (insert x I) := by change (insert x I).card ≤ k+1; omega
    have hq : Q (insert x I) := by
      by_cases hlt : I.card < k
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, Finset.mem_insert_self _ _⟩
    exact hx (hm _ (Finset.subset_insert _ _) hp hq ▸ Finset.mem_insert_self _ _)
  · intro queries hqueries
    let S := ((Finset.univ : Finset E).erase x).powersetCard k
    have hS : queries.card < S.card := by
      simpa [S, Finset.card_powersetCard, Finset.card_erase_of_mem] using hqueries
    have hx (I : Finset E) (hI : I ∈ S) : x ∉ I := by
      intro h
      exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hI).1 h)).1 rfl
    have hn : ∃ I ∈ S, insert x I ∉ queries := by
      by_contra! h
      apply (Nat.not_le_of_lt hS)
      apply Finset.card_le_card_of_injOn (insert x)
      · exact fun I hI => h I hI
      · intro I hI J hJ he
        simpa only [Finset.erase_insert (hx I hI), Finset.erase_insert (hx J hJ)] using
          congrArg (fun T : Finset E => T.erase x) he
    obtain ⟨I, hI, hq⟩ := hn
    have hcard := (Finset.mem_powersetCard.mp hI).2
    have hB := Finset.card_insert_of_notMem (hx I hI)
    rw [hcard] at hB
    let P' (J : Finset E) := P J ∧ J ≠ insert x I
    refine ⟨P', OMA.P_mo_129961.missingBase (by omega) hB, ?_, ?_⟩
    · intro J hJ
      exact ⟨fun hp => ⟨hp, fun he => hq (he ▸ hJ)⟩, And.left⟩
    · intro hall
      have hPI : P' I := ⟨by change I.card ≤ k+1; omega, fun he => by
        have := congrArg Finset.card he
        omega⟩
      apply hx I hI
      apply hall I hPI (Or.inl (by omega))
      intro J hIJ hPJ hQJ
      by_cases hIJ' : J = I
      · exact hIJ'
      have hc : I.card < J.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hIJ, Ne.symm hIJ'⟩)
      have hj : J.card = k+1 ∧ x ∈ J := hQJ.resolve_left (by omega)
      have hsub : insert x I ⊆ J := Finset.insert_subset_iff.mpr ⟨hj.2, hIJ⟩
      exact False.elim (hPJ.2 (Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
