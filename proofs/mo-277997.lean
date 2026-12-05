import OMAStatements.S_mo_277997

open OMA.S_mo_277997

namespace OMA.P_mo_277997

end OMA.P_mo_277997

open scoped Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_277997.main := by
  intro S a n
  constructor
  · intro hfin
    classical
    haveI : Fintype (Structures a n) := Fintype.ofFinite _
    haveI : Fintype (IsoTypes a n) := Fintype.ofFinite _
    have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (Equiv.Perm (Fin n)) (Structures a n)
    have hfix : ∀ σ : Equiv.Perm (Fin n), Nat.card (Fixed a n σ) =
        Fintype.card (MulAction.fixedBy (Structures a n) σ) := by
      intro σ
      rw [← Nat.card_eq_fintype_card]
      apply Nat.card_congr
      refine Equiv.subtypeEquivRight (fun R => ?_)
      rw [MulAction.mem_fixedBy]
      constructor
      · intro h; funext t; exact h t
      · intro h t; exact congrFun h t
    simp_rw [hfix]
    rw [hB, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
      Nat.mul_div_cancel _ n.factorial_pos]
  · intro hinf
    have hS : #(Structures a n) = 2 ^ #(Tuples a n) := by
      rw [Cardinal.mk_arrow]; simp
    apply le_antisymm
    · rw [← hS]; exact Cardinal.mk_quotient_le
    · have h1 : #(Structures a n) ≤ #(IsoTypes a n) * ℵ₀ := by
        apply Cardinal.mk_le_mk_mul_of_mk_preimage_le
          (Quotient.mk'' : Structures a n → IsoTypes a n)
        intro b
        refine Quotient.inductionOn' b (fun R => ?_)
        apply le_of_lt
        rw [Cardinal.lt_aleph0_iff_set_finite]
        refine Set.Finite.subset (Set.finite_range (fun σ : Equiv.Perm (Fin n) => σ • R)) ?_
        intro R' hR'
        have h2 : R' ∈ MulAction.orbit (Equiv.Perm (Fin n)) R := Quotient.exact' hR'
        exact h2
      rcases le_or_gt ℵ₀ #(IsoTypes a n) with h | h
      · rwa [Cardinal.mul_aleph0_eq h, hS] at h1
      · exfalso
        have h3 : #(Structures a n) ≤ ℵ₀ :=
          h1.trans (by
            calc #(IsoTypes a n) * ℵ₀ ≤ ℵ₀ * ℵ₀ := mul_le_mul' h.le le_rfl
              _ = ℵ₀ := Cardinal.aleph0_mul_aleph0)
        rw [hS] at h3
        exact absurd (lt_of_le_of_lt (h3.trans (Cardinal.aleph0_le_mk _)) (Cardinal.cantor _))
          (lt_irrefl _)
