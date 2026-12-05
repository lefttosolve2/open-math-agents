import OMAStatements.S_mo_277997

open OMA.S_mo_277997
open scoped Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_277997.main := by
  intro S a n
  let G := Equiv.Perm (Fin n)
  let X := Structures a n
  let Q := IsoTypes a n
  classical
  have fixed (g : G) : MulAction.fixedBy X g = {R | ∀ t : Tuples a n,
      R ⟨t.1, g.symm ∘ t.2⟩ = R t} := by
    ext R
    change (g • R = R) ↔ _
    exact funext_iff
  constructor
  · intro _
    letI := Fintype.ofFinite X
    letI := Fintype.ofFinite Q
    letI (g : G) := Fintype.ofFinite (MulAction.fixedBy X g)
    have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
    simp only [← Nat.card_eq_fintype_card] at hb
    have he (g : G) : Nat.card (MulAction.fixedBy X g) = Nat.card (Fixed a n g) := by
      rw [fixed]
      rfl
    simp_rw [he] at hb
    change (∑ g : G, Nat.card (Fixed a n g)) = Nat.card Q * Nat.card G at hb
    have hg : Nat.card G = n.factorial := by
      simp [G, Nat.card_eq_fintype_card, Fintype.card_perm]
    rw [hb, hg, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
  · intro _
    haveI : Infinite X := Infinite.of_injective (fun t => Function.update
        (fun _ : Tuples a n => false) t true) <| by
      intro x y h
      by_contra hne
      have he := congrFun h x
      simp [Function.update, hne] at he
    haveI : Infinite Q := by
      by_contra! h
      haveI : Finite Q := h
      haveI : Finite X := Finite.of_finite_mulAction_orbitRel_quotient G X
      exact not_finite X
    have hl : #Q ≤ #X := Cardinal.mk_le_of_surjective Quotient.mk_surjective
    have hsur : Function.Surjective (fun p : ULift G × Q => p.1.down • p.2.out) := by
      intro x
      let q : Q := Quotient.mk'' x
      have hq : MulAction.orbitRel G X x q.out :=
        Quotient.exact' (Quotient.out_eq' q).symm
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hq
      exact ⟨(⟨g⟩, q), hg⟩
    have hu := Cardinal.mk_le_of_surjective hsur
    simp only [Cardinal.mk_prod, Cardinal.lift_id] at hu
    have hmul : #(ULift G) * #Q = #Q :=
      (Cardinal.mul_eq_max_of_aleph0_le_right (Cardinal.mk_ne_zero _)
        (Cardinal.aleph0_le_mk Q)).trans
        (max_eq_right (Cardinal.mk_lt_aleph0.le.trans (Cardinal.aleph0_le_mk Q)))
    rw [hmul] at hu
    rw [le_antisymm hl hu]
    simp [X, Cardinal.mk_arrow]
