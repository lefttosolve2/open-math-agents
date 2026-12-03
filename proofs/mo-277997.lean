import OMAStatements.S_mo_277997

open Finset Cardinal OMA.S_mo_277997
open scoped Cardinal

namespace OMA.X_mo_277997

universe u

private theorem burnside : type_of% @OMA.S_mo_277997.main.{u} := by
  classical
  intro S a n
  let X := Structures a n
  let G := Equiv.Perm (Fin n)
  let Q := IsoTypes a n
  constructor
  · intro ht
    letI : Fintype (Tuples a n) := Fintype.ofFinite _
    letI : Fintype X := inferInstanceAs (Fintype (Tuples a n → Bool))
    letI : Fintype Q := Fintype.ofFinite _
    letI (g : G) : Fintype (MulAction.fixedBy X g) := Fintype.ofFinite _
    have hf (σ : G) : Nat.card (Fixed a n σ) = Fintype.card (MulAction.fixedBy X σ) := by
      letI : Fintype (Fixed a n σ) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      apply Fintype.card_congr
      apply Equiv.subtypeEquivRight
      intro v
      change (∀ t : Tuples a n, v ⟨t.1,σ.symm ∘ t.2⟩ = v t) ↔ σ • v = v
      exact ⟨funext,fun h t => congrFun h t⟩
    simp_rw [hf]
    rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X,Nat.card_eq_fintype_card]
    change Fintype.card Q = Fintype.card Q * Fintype.card (Equiv.Perm (Fin n)) / n.factorial
    rw [Fintype.card_perm,Fintype.card_fin,Nat.mul_div_cancel _ (Nat.factorial_pos _)]
  · intro ht
    have hinj : Function.Injective (fun t : Tuples a n => (fun v => decide (v=t)) : Tuples a n → X) := by
      intro t u h
      have hr := congrFun h t
      simp at hr
      exact hr
    letI : Infinite X := Infinite.of_injective _ hinj
    let e : ULift.{u} G × Q → X := fun x => x.1.down • x.2.out
    have he : Function.Surjective e := by
      intro x
      let q : X → Q := Quotient.mk _
      have hh : q x = q (q x).out := (Quotient.out_eq (q x)).symm
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hh))
      exact ⟨⟨⟨g⟩,q x⟩,hg⟩
    have hInf : ℵ₀ ≤ #X := aleph0_le_mk X
    have h := mk_le_of_surjective he
    rw [mk_prod,lift_id,lift_id] at h
    have hg : #(ULift.{u} G) < ℵ₀ := lt_aleph0_of_finite _
    rw [mul_eq_max' (hInf.trans h)] at h
    have hQ : #Q = #X := (mk_le_of_surjective
      (show Function.Surjective (Quotient.mk _ : X → Q) from Quotient.mk_surjective)).antisymm
      ((le_max_iff.mp h).resolve_left (hg.trans_le hInf).not_ge)
    rw [show #(IsoTypes a n) = #Q from rfl,hQ]
    simp [X,Structures,mk_arrow,mk_bool]

end OMA.X_mo_277997

theorem OMA.solution : type_of% @OMA.S_mo_277997.main := OMA.X_mo_277997.burnside
