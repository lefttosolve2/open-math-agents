import OMAStatements.S_mo_391426

namespace OMA.P_mo_391426

open OMA.S_mo_391426

theorem solution : type_of% @OMA.S_mo_391426.main := by
  intro n k E
  refine ⟨?_, Finset.card_powersetCard k E, ?_⟩
  · intro S
    unfold enumerate
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hfst, hsnd⟩
      refine ⟨hsub, hcard, ?_, ?_⟩
      · exact Finset.card_image_iff.mp (hfst.trans hcard.symm)
      · exact Finset.card_image_iff.mp (hsnd.trans hcard.symm)
    · rintro ⟨hsub, hcard, hfst, hsnd⟩
      exact ⟨⟨hsub, hcard⟩, (Finset.card_image_of_injOn hfst).trans hcard,
        (Finset.card_image_of_injOn hsnd).trans hcard⟩
  · rw [Finset.card_powersetCard]
    have hE_le : E.card ≤ n ^ 2 := by
      calc E.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ E
        _ = n * n := by simp
        _ = n ^ 2 := (sq n).symm
    have hch : E.card.choose k ≤ E.card ^ k := by
      calc E.card.choose k = E.card.descFactorial k / k.factorial :=
            Nat.choose_eq_descFactorial_div_factorial _ _
        _ ≤ E.card.descFactorial k := Nat.div_le_self _ _
        _ ≤ E.card ^ k := Nat.descFactorial_le_pow _ _
    calc E.card.choose k ≤ E.card ^ k := hch
      _ ≤ (n ^ 2) ^ k := Nat.pow_le_pow_left hE_le k
      _ = n ^ (2 * k) := (pow_mul n 2 k).symm

end OMA.P_mo_391426

theorem OMA.solution : type_of% @OMA.S_mo_391426.main :=
  OMA.P_mo_391426.solution
