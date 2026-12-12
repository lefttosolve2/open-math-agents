import OMAStatements.S_mo_403372

open OMA.S_mo_403372 (survivors)

private theorem cardAvoidPair {n : ℕ} [NeZero n] {a b : ZMod n} (h : a ≠ b) :
    Nat.card {x : ZMod n // x ≠ a ∧ x ≠ b} = n - 2 := by
  let s : Finset (ZMod n) := Finset.univ \ {a, b}
  have e : {x : ZMod n // x ≠ a ∧ x ≠ b} ≃ ↥s :=
    Equiv.subtypeEquivRight fun x => by simp [s, not_or]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  change (Finset.univ \ {a, b}).card = n - 2
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
    Finset.card_pair h]

theorem OMA.solution : type_of% @OMA.S_mo_403372.main := by
  intro p q _ _ hpq a b c d hab hcd
  let e := (ZMod.chineseRemainder hpq).toEquiv
  have he : ↥(survivors p q hpq a b c d) ≃
      {x : ZMod p // x ≠ a ∧ x ≠ b} × {y : ZMod q // y ≠ c ∧ y ≠ d} :=
    (e.subtypeEquiv fun x => by simp [survivors, e, and_assoc]).trans Equiv.subtypeProdEquivProd
  rw [← Fintype.card_coe (survivors p q hpq a b c d), ← Nat.card_eq_fintype_card,
    Nat.card_congr he, Nat.card_prod, cardAvoidPair hab, cardAvoidPair hcd]
