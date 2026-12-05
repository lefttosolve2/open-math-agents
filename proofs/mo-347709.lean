import OMAStatements.S_mo_347709
import Mathlib

open OMA.S_mo_347709

theorem OMA.solution : type_of% @OMA.S_mo_347709.main := by
  classical
  intro p G _ _ _ A _ _ s hs
  constructor
  · rintro ⟨H, hH⟩
    have hb := Subgroup.isComplement_subgroup_right_iff_bijective.mp hH.symm
    let e : H ≃ G ⧸ A := Equiv.ofBijective _ hb
    let r (q : G ⧸ A) : G := (e.symm q).1
    have hr (q : G ⧸ A) : QuotientGroup.mk' A (r q) = q :=
      e.apply_symm_apply q
    have hm (x y : G ⧸ A) : r x * r y = r (x * y) := by
      have hh : (e.symm x) * (e.symm y) = e.symm (x * y) := by
        apply e.injective
        change QuotientGroup.mk' A (r x * r y) = QuotientGroup.mk' A (r (x * y))
        rw [map_mul, hr, hr, hr]
      exact congrArg Subtype.val hh
    let u (q : G ⧸ A) : A := ⟨r q * (s q)⁻¹, (QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' A (r q * (s q)⁻¹) = 1
      rw [map_mul, map_inv, hr, hs, mul_inv_cancel])⟩
    refine ⟨u, fun x y => ?_⟩
    have hu (q : G ⧸ A) : (u q : G) = r q * (s q)⁻¹ := rfl
    rw [hu, hu, hu, ← hm]
    group
  · rintro ⟨u, hu⟩
    let r (q : G ⧸ A) : G := (u q : G) * s q
    have hr (q : G ⧸ A) : QuotientGroup.mk' A (r q) = q := by
      have hm : QuotientGroup.mk' A (u q : G) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (u q).2
      change QuotientGroup.mk' A ((u q : G) * s q) = q
      rw [map_mul, hm, hs, one_mul]
    have hmul (x y : G ⧸ A) : r x * r y = r (x * y) := by
      have he := congrArg (fun z : G => z * s (x * y)) (hu x y)
      convert he using 1 <;> (dsimp [r]; group)
    let f : G ⧸ A →* G :=
      { toFun := r
        map_one' := by
          have he := hmul 1 1
          rw [mul_one] at he
          exact mul_left_cancel (he.trans (mul_one (r 1)).symm)
        map_mul' := fun x y => (hmul x y).symm }
    refine ⟨f.range, Subgroup.IsComplement'.symm ?_⟩
    apply Subgroup.isComplement_subgroup_right_iff_bijective.mpr
    constructor
    · rintro ⟨a, qa, rfl⟩ ⟨b, qb, rfl⟩ hab
      change QuotientGroup.mk' A (r qa) = QuotientGroup.mk' A (r qb) at hab
      rw [hr, hr] at hab
      subst qb
      rfl
    · intro q
      exact ⟨⟨f q, q, rfl⟩, hr q⟩
