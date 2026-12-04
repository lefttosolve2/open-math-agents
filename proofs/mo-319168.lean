import OMAStatements.S_mo_319168

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_319168.main := by
  classical
  intro n k d _
  let Word := Fin d → Bool
  let Addr := Fin n → Word
  let bad : Finset Addr := univ.filter fun a => ∃ w : Word, k < (univ.filter fun i => a i = w).card
  let indices : Finset (Word × Finset (Fin n)) := univ ×ˢ (univ.powersetCard (k + 1))
  let bucket (q : Word × Finset (Fin n)) : Finset Addr :=
    univ.filter (fun a => ∀ i ∈ q.2, a i = q.1)
  have hsub : bad ⊆ indices.biUnion bucket := by
    intro a ha
    obtain ⟨w, hw⟩ := (mem_filter.mp ha).2
    obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hw)
    apply mem_biUnion.mpr
    refine ⟨(w, s), ?_, mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩⟩
    · simp [indices, mem_powersetCard, hcard]
    · exact (mem_filter.mp (hs hi)).2
  have hb (q : Word × Finset (Fin n)) (hq : q ∈ indices) :
      (bucket q).card ≤ (2 ^ d) ^ (n - (k + 1)) := by
    have hs : q.2.card = k + 1 := (mem_powersetCard.mp (mem_product.mp hq).2).2
    let f : ↥(bucket q) → ↥(q.2ᶜ) → Word :=
      fun a i => a.val i.val
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ q.2
      · exact ((mem_filter.mp a.property).2 i hi).trans ((mem_filter.mp b.property).2 i hi).symm
      · exact congrFun hab ⟨i, mem_compl.mpr hi⟩
    have hle := Fintype.card_le_of_injective f hf
    simpa [Fintype.card_fun, Finset.card_compl, hs, Word] using hle
  have hcards : indices.card = (2 ^ d) * n.choose (k + 1) := by
    simp [indices, Finset.card_powersetCard, Fintype.card_fun, Word]
  have hbad : Nat.card {a : Addr // ∃ w : Word, k < (univ.filter fun i => a i = w).card} =
      bad.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype bad (by intro a; simp [bad])
  rw [hbad, ← hcards]
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul indices bucket _ hb)
