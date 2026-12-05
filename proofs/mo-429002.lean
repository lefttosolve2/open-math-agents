import OMAStatements.S_mo_429002

theorem OMA.S_mo_429002.choose_two_gap {k : ℕ} (hk : 4 ≤ k) :
    ∀ {r : ℕ}, r < k → r.choose 2 + k < k.choose 2 + r := by
  induction k, hk using Nat.le_induction with
  | base =>
      intro r hr
      interval_cases r <;> decide
  | succ k hk ih =>
      intro r hr
      have hstep : (k + 1).choose 2 = k + k.choose 2 := by
        rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
      by_cases hrk : r < k
      · have h := ih hrk
        omega
      · have hre : r = k := by omega
        subst r
        omega

theorem OMA.solution : type_of% @OMA.S_mo_429002.main := by
  classical
  intro n k E hE hk hkE
  constructor
  · constructor
    · rintro ⟨X, hXcard, hXE⟩
      refine ⟨X, Finset.subset_univ X, E \ X.powersetCard 2, Finset.sdiff_subset, ?_, ?_, ?_⟩
      · intro x _ e he hxe
        by_cases hx : x ∈ X
        · exact Or.inl hx
        · right
          exact Finset.mem_sdiff.mpr ⟨he, fun hp => hx ((Finset.mem_powersetCard.mp hp).1 hxe)⟩
      · simp [hXcard]
      · rw [Finset.card_sdiff_of_subset hXE, Finset.card_powersetCard, hXcard]
        omega
    · rintro ⟨X, _, Y, hYE, hcover, hcost, hbudget⟩
      have hXle : X.card ≤ k := by simpa using hcost
      have hsub : E \ Y ⊆ X.powersetCard 2 := by
        intro e he
        obtain ⟨heE, heY⟩ := Finset.mem_sdiff.mp he
        exact Finset.mem_powersetCard.mpr
          ⟨fun x hx => (hcover x (Finset.mem_univ x) e heE hx).resolve_right heY, hE e heE⟩
      have hremaining := Finset.card_sdiff_add_card_eq_card hYE
      have hpairs : (E \ Y).card ≤ X.card.choose 2 := by
        simpa only [Finset.card_powersetCard] using Finset.card_le_card hsub
      have hXcard : X.card = k := by
        by_contra hne
        have hlt : X.card < k := by omega
        have hgap := OMA.S_mo_429002.choose_two_gap hk hlt
        omega
      have hall : E \ Y = X.powersetCard 2 := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_powersetCard, hXcard]
        omega
      refine ⟨X, hXcard, ?_⟩
      rw [← hall]
      exact Finset.sdiff_subset
  · rw [Finset.sum_const_nat hE, Nat.mul_comm]
