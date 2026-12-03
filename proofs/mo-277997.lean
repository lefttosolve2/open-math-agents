import OMAStatements.S_mo_277997

namespace OMA.P_mo_277997

open OMA.S_mo_277997
open scoped Cardinal

private lemma finite_part {S : Type*} (a : S → ℕ) (n : ℕ)
    [Fintype (IsoTypes a n)]
    [∀ σ : Equiv.Perm (Fin n), Fintype (MulAction.fixedBy (Structures a n) σ)] :
    Nat.card (IsoTypes a n) =
      (∑ σ : Equiv.Perm (Fin n), Nat.card (Fixed a n σ)) / n.factorial := by
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (Structures a n)
  have hsum : (∑ σ : Equiv.Perm (Fin n), Nat.card (Fixed a n σ)) =
      ∑ σ : Equiv.Perm (Fin n), Fintype.card (MulAction.fixedBy (Structures a n) σ) := by
    apply Finset.sum_congr rfl
    intro σ _
    have heq : Fixed a n σ ≃ MulAction.fixedBy (Structures a n) σ :=
      { toFun := fun ⟨R, hR⟩ => ⟨R, funext hR⟩
        invFun := fun ⟨R, hR⟩ => ⟨R, fun t => congr_fun hR t⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  rw [hsum, hburn, Fintype.card_perm, Fintype.card_fin, Nat.card_eq_fintype_card,
    Nat.mul_div_cancel _ (Nat.factorial_pos n)]

theorem solution : ∀ (S : Type*) (a : S → ℕ) (n : ℕ),
    (∀ [Finite (Tuples a n)],
      Nat.card (IsoTypes a n) =
        (∑ σ : Equiv.Perm (Fin n), Nat.card (Fixed a n σ)) / n.factorial) ∧
    (∀ [Infinite (Tuples a n)], #(IsoTypes a n) = 2 ^ #(Tuples a n)) := by
  intro S a n
  constructor
  · intro _
    have hfin_struct : Finite (Structures a n) := Pi.finite
    have hfin_iso : Finite (IsoTypes a n) :=
      Finite.of_surjective (Quotient.mk'' : Structures a n → IsoTypes a n) Quotient.exists_rep
    have hfin_fix : ∀ σ : Equiv.Perm (Fin n), Finite (MulAction.fixedBy (Structures a n) σ) :=
      fun _ => Subtype.finite
    exact @finite_part S a n (Fintype.ofFinite _) (fun σ => Fintype.ofFinite _)
  · intro _
    have hcard_struct : #(Structures a n) = 2 ^ #(Tuples a n) := by
      rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.lift_ofNat, Cardinal.lift_id']
    have hle : #(IsoTypes a n) ≤ 2 ^ #(Tuples a n) := by
      rw [← hcard_struct]
      exact Cardinal.mk_quotient_le
    have hsurj : Function.Surjective
        (fun p : IsoTypes a n × ULift (Equiv.Perm (Fin n)) => p.2.down • Quotient.out p.1) := by
      intro R
      let q : IsoTypes a n := Quotient.mk'' R
      have hrel : MulAction.orbitRel (Equiv.Perm (Fin n)) (Structures a n) R (Quotient.out q) :=
        Quotient.exact (Quotient.out_eq q).symm
      rcases hrel with ⟨σ, hσ⟩
      exact ⟨(q, ULift.up σ), hσ⟩
    have hge_prod : 2 ^ #(Tuples a n) ≤ #(IsoTypes a n) * #(ULift (Equiv.Perm (Fin n))) := by
      rw [← hcard_struct]
      calc #(Structures a n)
          ≤ #(IsoTypes a n × ULift (Equiv.Perm (Fin n))) := Cardinal.mk_le_of_surjective hsurj
        _ = #(IsoTypes a n) * #(ULift (Equiv.Perm (Fin n))) := by
            rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    have hperm_lt : #(ULift (Equiv.Perm (Fin n))) < Cardinal.aleph0 := Cardinal.mk_lt_aleph0
    have hperm_ne : #(ULift (Equiv.Perm (Fin n))) ≠ 0 := Cardinal.mk_ne_zero _
    have hinf_pow : Cardinal.aleph0 ≤ 2 ^ #(Tuples a n) := by
      calc Cardinal.aleph0 ≤ #(Tuples a n) := Cardinal.aleph0_le_mk (Tuples a n)
        _ ≤ 2 ^ #(Tuples a n) := (Cardinal.cantor _).le
    have hiso_inf : Cardinal.aleph0 ≤ #(IsoTypes a n) := by
      by_contra hlt
      push Not at hlt
      have hprod_lt : #(IsoTypes a n) * #(ULift (Equiv.Perm (Fin n))) < Cardinal.aleph0 :=
        Cardinal.mul_lt_aleph0 hlt hperm_lt
      exact not_lt_of_ge (hinf_pow.trans hge_prod) hprod_lt
    have hmul_eq : #(IsoTypes a n) * #(ULift (Equiv.Perm (Fin n))) = #(IsoTypes a n) := by
      rw [Cardinal.mul_eq_max_of_aleph0_le_left hiso_inf hperm_ne]
      exact max_eq_left (hperm_lt.le.trans hiso_inf)
    exact le_antisymm hle (hmul_eq ▸ hge_prod)

end OMA.P_mo_277997

theorem OMA.solution : type_of% @OMA.S_mo_277997.main := OMA.P_mo_277997.solution
