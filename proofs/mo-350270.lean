import OMAStatements.S_mo_350270

open OMA.S_mo_350270 (count surviving)

theorem OMA.solution : type_of% @OMA.S_mo_350270.main := by
  constructor
  · intro m n hmn
    let e := ZMod.chineseRemainder hmn
    have he : surviving (m * n) ≃ surviving m × surviving n :=
      (e.toEquiv.subtypeEquiv (fun x => by
        change (IsUnit x ∧ IsUnit (x + 2)) ↔
          (IsUnit (e x).1 ∧ IsUnit ((e x).1 + 2)) ∧
          (IsUnit (e x).2 ∧ IsUnit ((e x).2 + 2))
        rw [← isUnit_map_iff e x, ← isUnit_map_iff e (x + 2), map_add, map_ofNat]
        simp only [Prod.isUnit_iff, Prod.fst_add, Prod.snd_add, Prod.fst_ofNat,
          Prod.snd_ofNat]
        tauto)).trans Equiv.subtypeProdEquivProd
    exact (Nat.card_congr he).trans (Nat.card_prod _ _)
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    let s : Finset (ZMod p) := Finset.univ \ {0, -2}
    have e : surviving p ≃ ↥s := Equiv.subtypeEquivRight fun x => by
      simp only [s, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or, isUnit_iff_ne_zero, Ne]
      rw [eq_neg_iff_add_eq_zero]
    rw [count, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    change (Finset.univ \ ({0, -2} : Finset (ZMod p))).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
    split_ifs with h
    · subst p
      have ht : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
      simp [ht]
    · have ht : (2 : ZMod p) ≠ 0 := by
        intro hz
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
        exact h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
      rw [Finset.card_pair (show (0 : ZMod p) ≠ -2 by simpa [eq_comm] using ht)]
