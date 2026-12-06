import OMAStatements.S_mo_277997

/-!
# Proof of MathOverflow 277997 (Counting isomorphism types of relational structures)

We prove both parts of `OMA.S_mo_277997.main` for an arbitrary relational signature `a : S → ℕ`
and domain size `n : ℕ`:
1. When `Tuples a n` is finite, `Structures a n` is finite and `Fixed a n σ` is in bijection
   with `MulAction.fixedBy (Structures a n) σ`, so Burnside's lemma
   (`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`) yields the quotient size upon
   dividing by `n.factorial`.
2. When `Tuples a n` is infinite, `#(Structures a n) = 2 ^ #(Tuples a n) ≥ ℵ₀`, and
   `Structures a n` injects into `IsoTypes a n × ULift (Equiv.Perm (Fin n))` by choosing a
   canonical orbit representative via `Quotient.out`; standard cardinal arithmetic gives
   `#(IsoTypes a n) = #(Structures a n) = 2 ^ #(Tuples a n)`.
-/

namespace OMA.P_mo_277997

open OMA.S_mo_277997
open scoped Cardinal

private lemma finite_part {S : Type*} (a : S → ℕ) (n : ℕ) [Finite (Tuples a n)] :
    Nat.card (IsoTypes a n) =
      (∑ σ : Equiv.Perm (Fin n), Nat.card (Fixed a n σ)) / n.factorial := by
  classical
  let _ : Fintype (Tuples a n) := Fintype.ofFinite (Tuples a n)
  let _ : Fintype (Structures a n) := Pi.instFintype
  let _ : Fintype (IsoTypes a n) := Fintype.ofFinite (IsoTypes a n)
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (Structures a n)
  have hfix : ∀ σ : Equiv.Perm (Fin n),
      Nat.card (Fixed a n σ) = Nat.card (MulAction.fixedBy (Structures a n) σ) := by
    intro σ
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨R, hR⟩ => ⟨R, funext hR⟩
        invFun := fun ⟨R, hR⟩ => ⟨R, fun t => congr_fun hR t⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hsum : (∑ σ : Equiv.Perm (Fin n), Nat.card (Fixed a n σ)) =
      Nat.card (IsoTypes a n) * n.factorial := by
    simp_rw [hfix]
    simp only [Nat.card_eq_fintype_card]
    rw [hburn, Fintype.card_perm, Fintype.card_fin]
  rw [hsum, Nat.mul_div_cancel _ (Nat.factorial_pos n)]

private lemma infinite_part {S : Type*} (a : S → ℕ) (n : ℕ) [Infinite (Tuples a n)] :
    #(IsoTypes a n) = 2 ^ #(Tuples a n) := by
  have hstruct : #(Structures a n) = 2 ^ #(Tuples a n) := by
    have heq : Structures a n ≃ (Tuples a n → ULift Bool) :=
      Equiv.piCongrRight fun _ => Equiv.ulift.symm
    rw [Cardinal.mk_congr heq, Cardinal.mk_arrow]
    simp
  rw [← hstruct]
  apply le_antisymm
  · exact Cardinal.mk_le_of_surjective Quotient.mk_surjective
  · have hinj_fun : Function.Injective (fun R : Structures a n =>
        let q : IsoTypes a n := Quotient.mk _ R
        have hex : ∃ σ : Equiv.Perm (Fin n), σ • R = Quotient.out q :=
          Quotient.exact (Quotient.out_eq q)
        (q, ULift.up (Classical.choose hex))) := by
      intro R1 R2 heq
      let q1 : IsoTypes a n := Quotient.mk _ R1
      let q2 : IsoTypes a n := Quotient.mk _ R2
      have hq : q1 = q2 := congrArg Prod.fst heq
      have hσ := congrArg (fun p => ULift.down p.2) heq
      dsimp only at hσ
      have hex1 : ∃ σ : Equiv.Perm (Fin n), σ • R1 = Quotient.out q1 :=
        Quotient.exact (Quotient.out_eq q1)
      have hex2 : ∃ σ : Equiv.Perm (Fin n), σ • R2 = Quotient.out q2 :=
        Quotient.exact (Quotient.out_eq q2)
      have hact : Classical.choose hex1 • R1 = Classical.choose hex1 • R2 := by
        rw [Classical.choose_spec hex1, hσ, Classical.choose_spec hex2, hq]
      calc R1 = (Classical.choose hex1)⁻¹ • (Classical.choose hex1 • R1) := by simp
        _ = (Classical.choose hex1)⁻¹ • (Classical.choose hex1 • R2) := by rw [hact]
        _ = R2 := by simp
    have hle_prod := Cardinal.mk_le_of_injective hinj_fun
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id] at hle_prod
    have hale_tup : ℵ₀ ≤ #(Tuples a n) := Cardinal.aleph0_le_mk_iff.mpr inferInstance
    have hale_struct : ℵ₀ ≤ #(Structures a n) := by
      rw [hstruct]
      exact le_trans hale_tup (Cardinal.cantor _).le
    have hfin_perm : #(ULift (Equiv.Perm (Fin n))) < ℵ₀ :=
      Cardinal.lt_aleph0_of_finite _
    have hale_iso : ℵ₀ ≤ #(IsoTypes a n) := by
      by_contra hlt
      rw [not_le] at hlt
      have hprod_lt : #(IsoTypes a n) * #(ULift (Equiv.Perm (Fin n))) < ℵ₀ :=
        Cardinal.mul_lt_aleph0 hlt hfin_perm
      exact not_lt_of_ge (le_trans hale_struct hle_prod) hprod_lt
    have hperm_le : #(ULift (Equiv.Perm (Fin n))) ≤ #(IsoTypes a n) :=
      le_trans hfin_perm.le hale_iso
    rw [Cardinal.mul_eq_left hale_iso hperm_le (Cardinal.mk_ne_zero _)] at hle_prod
    exact hle_prod

end OMA.P_mo_277997

theorem OMA.solution : type_of% @OMA.S_mo_277997.main := by
  intro S a n
  exact ⟨OMA.P_mo_277997.finite_part a n, OMA.P_mo_277997.infinite_part a n⟩
