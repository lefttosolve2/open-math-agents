import OMAStatements.S_mo_159342

open OMA.S_mo_159342 Equiv Finset Polynomial
open scoped Classical
namespace GridCount

variable {V : Type} [Fintype V] [DecidableEq V]

-- A forced red set and a forbidden blue set leave an ordinary choice.
lemma free_choice (R B : Finset V) (k : ℕ) :
    ((univ.powersetCard k).filter fun S : Finset V => R ⊆ S ∧ Disjoint S B).card =
    if Disjoint R B ∧ R.card ≤ k then
      (Fintype.card V - (R ∪ B).card).choose (k - R.card) else 0 := by
  split
  next h =>
    have size : (univ \ (R ∪ B)).card = Fintype.card V - (R ∪ B).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
    rw [← size, ← card_powersetCard]
    apply Finset.card_bij (fun S _ => S \ R)
    · intro S hS
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS
      refine mem_powersetCard.mpr ⟨?_, by rw [card_sdiff_of_subset hS.2.1, hS.1]⟩
      intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim
        (mem_sdiff.mp hx).2 (disjoint_left.mp hS.2.2 (mem_sdiff.mp hx).1)⟩
    · intro S hS T hT he
      have hs := (mem_filter.mp hS).2.1
      have ht := (mem_filter.mp hT).2.1
      exact (sdiff_union_of_subset hs).symm.trans
        ((congrArg (· ∪ R) he).trans (sdiff_union_of_subset ht))
    · intro U hU
      obtain ⟨hu, hc⟩ := mem_powersetCard.mp hU
      have hd : Disjoint U (R ∪ B) :=
        disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hu hx)).2
      obtain ⟨hr,hb⟩ := disjoint_union_right.mp hd
      refine ⟨U ∪ R, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        subset_union_right, disjoint_union_left.mpr ⟨hb,h.1⟩⟩, ?_⟩
      · rw [card_union_of_disjoint hr, hc, Nat.sub_add_cancel h.2]
      · ext x
        simp only [mem_sdiff, mem_union]
        exact ⟨fun hx => hx.1.resolve_right hx.2, fun hx => ⟨Or.inl hx, disjoint_left.mp hr hx⟩⟩
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨hc, hr, hb⟩ := mem_filter.mp hs
    exact h ⟨hb.mono_left hr, (card_le_card hr).trans_eq (mem_powersetCard.mp hc).2⟩


lemma choices (E T : Finset (V × V)) (k : ℕ) (ht : T ⊆ E) :
    ((univ.powersetCard k).filter fun S : Finset V => T ⊆ cut E S).card = completions T k := by
  unfold completions
  rw [← free_choice]
  congr 1
  apply filter_congr
  intro S _
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp (h he)).2.1
    · refine disjoint_left.mpr fun y hy hm => ?_
      obtain ⟨e,he,rfl⟩ := mem_image.mp hm
      exact (mem_filter.mp (h he)).2.2 hy
  · rintro ⟨hr, hb⟩ e he
    exact mem_filter.mpr ⟨ht he, hr (mem_image_of_mem _ he),
      fun h => disjoint_left.mp hb h (mem_image_of_mem _ he)⟩

-- The directed cut of each red set contributes exactly X to the power of its size.
lemma expand (E : Finset (V × V)) (k : ℕ) :
    distribution E k = ∑ S ∈ univ.powersetCard k, (X : Polynomial ℤ)^(cut E S).card := by
  let p : Finset (V × V) → Polynomial ℤ := fun T => (X - 1)^T.card
  calc
    _ = ∑ T ∈ E.powerset, ∑ S ∈ univ.powersetCard k,
          if T ⊆ cut E S then p T else 0 := by
      apply sum_congr rfl
      intro T hT
      rw [← sum_filter, sum_const, choices E T k (mem_powerset.mp hT)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro S _
      have hf : E.powerset.filter (fun T => T ⊆ cut E S) = (cut E S).powerset := by
        ext T
        simp only [mem_filter, mem_powerset]
        exact ⟨And.right, fun h => ⟨h.trans (filter_subset _ _),h⟩⟩
      rw [← sum_filter, hf]
      simpa [p] using (prod_one_add (f := fun _ => (X : Polynomial ℤ) - 1) (cut E S)).symm


lemma possible (E : Finset (V × V)) (k : ℕ) :
    (distribution E k).support = (univ.powersetCard k).image fun S => (cut E S).card := by
  ext j
  rw [mem_support_iff, expand, finsetSum_coeff]
  simp only [coeff_X_pow, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    Int.natCast_ne_zero, mem_image]
  rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
  simp [Finset.Nonempty, eq_comm]

lemma pair_count (E : Finset (V × V)) (k : ℕ) :
    (totals E k).card = (distribution E k).support.card := by
  let f : ℕ → ℕ × ℕ := fun j => (E.card / 2 - j, j)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  have he : totals E k = (distribution E k).support.image f := by
    rw [possible, image_image]
    rfl
  rw [he, card_image_of_injective _ hf]

end GridCount

theorem OMA.solution : type_of% @OMA.S_mo_159342.main := by
  intro A B C k1 k2 _ _ _ _
  refine ⟨GridCount.pair_count _ _, ?_⟩
  let G := symmetries A B C
  let Y := Set.powersetCard (Box A B C) k1
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite Y
  let _ : ∀ g : G, Fintype (MulAction.fixedBy Y g) := fun _ => Fintype.ofFinite _
  let _ := Fintype.ofFinite (Quotient (MulAction.orbitRel G Y))
  change Nat.card (Quotient (MulAction.orbitRel G Y)) =
    (∑ g : G, Nat.card (MulAction.fixedBy Y g)) / Nat.card G
  simp only [Nat.card_eq_fintype_card]
  rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G Y,
    Nat.mul_div_cancel _ Fintype.card_pos]

