import OMAStatements.S_mo_319168

-- Problem: mo-319168
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_319168.main := by
  intro n k d hkn
  have hWc : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
    (Finset.univ.filter fun a : Fin n → Fin d → Bool =>
      ∃ w : Fin d → Bool, k < ((Finset.univ : Finset (Fin n)).filter fun i => a i = w).card)
    (fun a => by simp)]
  let s : Finset ((Fin d → Bool) × Finset (Fin n)) :=
    Finset.univ ×ˢ Finset.powersetCard (k + 1) Finset.univ
  let t : (Fin d → Bool) × Finset (Fin n) → Finset (Fin n → Fin d → Bool) :=
    fun p => Finset.univ.filter (fun a => ∀ i ∈ p.2, a i = p.1)
  have hsub : (Finset.univ.filter fun a : Fin n → Fin d → Bool =>
      ∃ w : Fin d → Bool, k < ((Finset.univ : Finset (Fin n)).filter fun i => a i = w).card) ⊆
      s.biUnion t := by
    intro a ha
    obtain ⟨w, hw⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hw)
    refine Finset.mem_biUnion.2 ⟨(w, S), ?_, ?_⟩
    · exact Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hSc⟩⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => (Finset.mem_filter.1 (hS hi)).2⟩
  have ht : ∀ p ∈ s, (t p).card ≤ (2 ^ d) ^ (n - (k + 1)) := by
    rintro ⟨w, S⟩ hp
    have hSc : S.card = k + 1 := (Finset.mem_powersetCard.1 (Finset.mem_product.1 hp).2).2
    have hinj : Set.InjOn (fun (a : Fin n → Fin d → Bool) (i : ↥(Sᶜ)) => a i.1) (t (w, S)) := by
      intro a ha b hb hab
      funext i
      by_cases hi : i ∈ S
      · rw [(Finset.mem_filter.1 ha).2 i hi, (Finset.mem_filter.1 hb).2 i hi]
      · exact congrFun hab ⟨i, Finset.mem_compl.2 hi⟩
    have h1 := Finset.card_le_card_of_injOn
      (t := (Finset.univ : Finset (↥(Sᶜ) → Fin d → Bool))) _ (fun a _ => Finset.mem_univ _) hinj
    have h2 : (Finset.univ : Finset (↥(Sᶜ) → Fin d → Bool)).card = (2 ^ d) ^ (n - (k + 1)) := by
      rw [Finset.card_univ, Fintype.card_fun, hWc, Fintype.card_coe, Finset.card_compl,
        Fintype.card_fin, hSc]
    rw [h2] at h1
    exact h1
  calc _ ≤ (s.biUnion t).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ s, (t p).card := Finset.card_biUnion_le
    _ ≤ s.card • (2 ^ d) ^ (n - (k + 1)) := Finset.sum_le_card_nsmul _ _ _ ht
    _ = (2 ^ d) * n.choose (k + 1) * (2 ^ d) ^ (n - (k + 1)) := by
      rw [Finset.card_product, Finset.card_univ, hWc, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
