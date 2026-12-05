import OMAStatements.S_mo_277997

-- Problem: How to count Isomorphism Types of arbitrary structures?
-- Upstream: formal-conjectures statements/mo-277997.lean:0 (declaration OMA.S_mo_277997.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

open scoped Cardinal Classical

universe u

private lemma part1 {S : Type u} (a : S → ℕ) (n : ℕ) [Finite (OMA.S_mo_277997.Tuples a n)] :
    Nat.card (OMA.S_mo_277997.IsoTypes a n) =
      (∑ σ : Equiv.Perm (Fin n), Nat.card (OMA.S_mo_277997.Fixed a n σ)) / n.factorial := by
  have : Fintype (OMA.S_mo_277997.Tuples a n) := Fintype.ofFinite _
  have hfix : ∀ σ : Equiv.Perm (Fin n),
      OMA.S_mo_277997.Fixed a n σ ≃ MulAction.fixedBy (OMA.S_mo_277997.Structures a n) σ := fun σ =>
    { toFun := fun ⟨R, hR⟩ => ⟨R, funext hR⟩
      invFun := fun ⟨R, hR⟩ => ⟨R, fun t => congr_fun hR t⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hsum :
      (∑ σ : Equiv.Perm (Fin n), Nat.card (OMA.S_mo_277997.Fixed a n σ)) =
        ∑ σ : Equiv.Perm (Fin n),
          Fintype.card (MulAction.fixedBy (OMA.S_mo_277997.Structures a n) σ) := by
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [Nat.card_congr (hfix σ), Nat.card_eq_fintype_card]
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (OMA.S_mo_277997.Structures a n)
  rw [Nat.card_eq_fintype_card, hsum, hburn, Fintype.card_perm, Fintype.card_fin,
    Nat.mul_div_cancel _ (Nat.factorial_pos n)]

private lemma part2 {S : Type u} (a : S → ℕ) (n : ℕ) [Infinite (OMA.S_mo_277997.Tuples a n)] :
    #(OMA.S_mo_277997.IsoTypes a n) = 2 ^ #(OMA.S_mo_277997.Tuples a n) := by
  have hstruct : #(OMA.S_mo_277997.Structures a n) = 2 ^ #(OMA.S_mo_277997.Tuples a n) := by
    have e : OMA.S_mo_277997.Structures a n ≃
        (OMA.S_mo_277997.Tuples a n → ULift.{u} Bool) :=
      Equiv.arrowCongr (Equiv.refl _) Equiv.ulift.symm
    rw [Cardinal.mk_congr e, Cardinal.mk_arrow, Cardinal.mk_uLift, Cardinal.mk_bool,
      Cardinal.lift_ofNat, Cardinal.lift_id, Cardinal.lift_id]
  have hle1 : #(OMA.S_mo_277997.IsoTypes a n) ≤ #(OMA.S_mo_277997.Structures a n) :=
    Cardinal.mk_le_of_surjective (fun x => Quotient.exists_rep x)
  let f : OMA.S_mo_277997.IsoTypes a n × ULift.{u} (Equiv.Perm (Fin n)) →
      OMA.S_mo_277997.Structures a n := fun p => p.2.down • Quotient.out p.1
  have hsurj : Function.Surjective f := by
    intro R
    let q : OMA.S_mo_277997.IsoTypes a n :=
      Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (OMA.S_mo_277997.Structures a n)) R
    have hrel : (MulAction.orbitRel (Equiv.Perm (Fin n)) (OMA.S_mo_277997.Structures a n))
        (Quotient.out q) R := Quotient.exact (Quotient.out_eq q)
    rw [MulAction.orbitRel_apply] at hrel
    rcases hrel with ⟨σ, hσ⟩
    refine ⟨(q, ULift.up σ⁻¹), ?_⟩
    change σ⁻¹ • Quotient.out q = R
    rw [← hσ, inv_smul_smul]
  have hle2 : #(OMA.S_mo_277997.Structures a n) ≤
      #(OMA.S_mo_277997.IsoTypes a n) * #(ULift.{u} (Equiv.Perm (Fin n))) := by
    calc #(OMA.S_mo_277997.Structures a n)
        ≤ #(OMA.S_mo_277997.IsoTypes a n × ULift.{u} (Equiv.Perm (Fin n))) :=
          Cardinal.mk_le_of_surjective hsurj
      _ = #(OMA.S_mo_277997.IsoTypes a n) * #(ULift.{u} (Equiv.Perm (Fin n))) := by
          rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  have hfin_perm : #(ULift.{u} (Equiv.Perm (Fin n))) < ℵ₀ :=
    Cardinal.lt_aleph0_of_finite _
  have hne_perm : #(ULift.{u} (Equiv.Perm (Fin n))) ≠ 0 :=
    Cardinal.mk_ne_zero _
  have hinf_T : ℵ₀ ≤ #(OMA.S_mo_277997.Tuples a n) :=
    Cardinal.aleph0_le_mk _
  have hinf_S : ℵ₀ ≤ #(OMA.S_mo_277997.Structures a n) := by
    rw [hstruct]
    exact hinf_T.trans (le_of_lt (Cardinal.cantor _))
  have hinf_I : ℵ₀ ≤ #(OMA.S_mo_277997.IsoTypes a n) := by
    by_contra hlt
    have hlt' : #(OMA.S_mo_277997.IsoTypes a n) < ℵ₀ := lt_of_not_ge hlt
    have hmul : #(OMA.S_mo_277997.IsoTypes a n) * #(ULift.{u} (Equiv.Perm (Fin n))) < ℵ₀ :=
      Cardinal.mul_lt_aleph0 hlt' hfin_perm
    exact not_lt_of_ge (hinf_S.trans hle2) hmul
  have hmul_eq : #(OMA.S_mo_277997.IsoTypes a n) * #(ULift.{u} (Equiv.Perm (Fin n))) =
      #(OMA.S_mo_277997.IsoTypes a n) :=
    Cardinal.mul_eq_left hinf_I (le_of_lt (hfin_perm.trans_le hinf_I)) hne_perm
  rw [← hstruct]
  exact le_antisymm hle1 (hmul_eq ▸ hle2)

theorem OMA.solution : type_of% @OMA.S_mo_277997.main := by
  intro S a n
  exact ⟨part1 a n, part2 a n⟩
