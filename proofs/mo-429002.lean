import OMAStatements.S_mo_429002

namespace OMA.X_mo_429002

private lemma clique_budget (k m : ℕ) (hk : 4 ≤ k) (hm : m < k) :
    m.choose 2 + k < k.choose 2 + m := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hsmall : k < 4
    · have he : k = 3 := by omega
      subst k
      interval_cases m <;> decide
    · have hstep : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        exact Nat.add_comm _ _
      rw [hstep]
      by_cases hmk : m = k
      · subst m
        omega
      · have h := ih (by omega) (by omega)
        omega

end OMA.X_mo_429002

open OMA.S_mo_429002 OMA.X_mo_429002 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_429002.main := by
  classical
  intro n k E hE hk hkc
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨X, hX, hsub⟩
      let Y := E \ X.powersetCard 2
      refine ⟨X, subset_univ _, Y, sdiff_subset, ?_, ?_, ?_⟩
      · intro x _ e he hxe
        by_cases h : e ∈ X.powersetCard 2
        · exact Or.inl ((mem_powersetCard.mp h).1 hxe)
        · exact Or.inr (mem_sdiff.mpr ⟨he, h⟩)
      · simp [hX]
      · have hy : Y.card = E.card - k.choose 2 := by
          rw [show Y.card = E.card - (X.powersetCard 2).card from card_sdiff_of_subset hsub,
            card_powersetCard, hX]
        omega
    · rintro ⟨X, _, Y, hY, hcov, hcost, hsize⟩
      let Z := E \ Y
      have hsub : Z ⊆ X.powersetCard 2 := by
        intro e he
        obtain ⟨heE, heY⟩ := mem_sdiff.mp he
        exact mem_powersetCard.mpr
          ⟨fun x hx => (hcov x (mem_univ _) e heE hx).resolve_right heY, hE e heE⟩
      have hX : X.card ≤ k := by simpa using hcost
      have hZ : Z.card ≤ X.card.choose 2 := by simpa using card_le_card hsub
      have hz : Z.card = E.card - Y.card := card_sdiff_of_subset hY
      have hy := card_le_card hY
      have hEq : X.card = k := by
        by_contra! hn
        have hstrict := clique_budget k X.card hk (by omega)
        omega
      have hcards : (X.powersetCard 2).card ≤ Z.card := by
        rw [card_powersetCard, hEq]
        omega
      have heq : Z = X.powersetCard 2 := eq_of_subset_of_card_le hsub hcards
      exact ⟨X, hEq, heq ▸ sdiff_subset⟩
  · calc
      (∑ e ∈ E, e.card) = ∑ _e ∈ E, (2 : ℕ) := sum_congr rfl hE
      _ = 2 * E.card := by simp [mul_comm]
