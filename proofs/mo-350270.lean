import OMAStatements.S_mo_350270
import Mathlib

open OMA.S_mo_350270 in
theorem OMA.solution : type_of% @OMA.S_mo_350270.main := by
  constructor
  · intro m n h
    let e := ZMod.chineseRemainder h
    have key : ∀ a : ZMod (m*n), (IsUnit a ∧ IsUnit (a+2)) ↔
        ((IsUnit (e a).1 ∧ IsUnit ((e a).1 + 2)) ∧ (IsUnit (e a).2 ∧ IsUnit ((e a).2 + 2))) := by
      intro a
      have h1 : IsUnit a ↔ IsUnit (e a) := (MulEquiv.isUnit_map e).symm
      have h2 : IsUnit (a+2) ↔ IsUnit (e (a+2)) := (MulEquiv.isUnit_map e).symm
      have h3 : e (a + 2) = ((e a).1 + 2, (e a).2 + 2) := by
        rw [map_add, map_ofNat]; rfl
      rw [h1, h2, h3, Prod.isUnit_iff, Prod.isUnit_iff]
      tauto
    unfold count surviving
    rw [Nat.card_congr ((Equiv.subtypeEquiv
        (q := fun c : ZMod m × ZMod n =>
          (IsUnit c.1 ∧ IsUnit (c.1+2)) ∧ (IsUnit c.2 ∧ IsUnit (c.2+2))) e.toEquiv key).trans
        (Equiv.subtypeProdEquivProd (p := fun a : ZMod m => IsUnit a ∧ IsUnit (a+2))
          (q := fun b : ZMod n => IsUnit b ∧ IsUnit (b+2)))),
      Nat.card_prod]
  · intro p hp
    have := Fact.mk hp
    classical
    unfold count surviving
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hset : (Finset.univ.filter (fun a : ZMod p => IsUnit a ∧ IsUnit (a+2)))
        = Finset.univ \ {0, -2} := by
      ext a
      simp [isUnit_iff_ne_zero, eq_neg_iff_add_eq_zero]
    rw [hset, Finset.card_univ_sdiff, ZMod.card]
    split_ifs with h2
    · have h0 : ((2:ℕ) : ZMod p) = 0 := by rw [ZMod.natCast_eq_zero_iff, h2]
      push_cast at h0
      rw [h0, neg_zero, Finset.pair_eq_singleton, Finset.card_singleton, h2]
    · have hne : (0 : ZMod p) ≠ -2 := by
        intro h
        have h0 : ((2:ℕ) : ZMod p) = 0 := by
          push_cast
          linear_combination h
        rw [ZMod.natCast_eq_zero_iff] at h0
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h0)
      rw [Finset.card_pair hne]
