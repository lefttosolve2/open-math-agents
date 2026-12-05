import OMAStatements.S_mo_234331

namespace OMA.P_mo_234331

open OMA.S_mo_234331

universe u v

theorem solution : type_of% @OMA.S_mo_234331.main := by
  intro R _ L _ _ B hleib
  constructor
  · let i : L →ₗ[R] U B :=
      { toFun := rightGen B
        map_add' := fun x y => by
          change RingQuot.mkAlgHom R (Rel B) (r R (x + y)) =
            RingQuot.mkAlgHom R (Rel B) (r R x) + RingQuot.mkAlgHom R (Rel B) (r R y)
          rw [← map_add]
          exact RingQuot.mkAlgHom_rel R (Rel.ra x y)
        map_smul' := fun a x => by
          change RingQuot.mkAlgHom R (Rel B) (r R (a • x)) =
            a • RingQuot.mkAlgHom R (Rel B) (r R x)
          rw [← map_smul]
          exact RingQuot.mkAlgHom_rel R (Rel.rs a x) }
    let Φl : L → Module.End R (R × L) := fun x =>
      { toFun := fun av => (0, B x av.2)
        map_add' := fun av bw => by ext <;> simp [map_add]
        map_smul' := fun c av => by ext <;> simp [map_smul] }
    let Φr : L → Module.End R (R × L) := fun x =>
      { toFun := fun av => (0, av.1 • x)
        map_add' := fun av bw => by ext <;> simp [add_smul]
        map_smul' := fun c av => by ext <;> simp [mul_smul] }
    let fFree : F R L →ₐ[R] Module.End R (R × L) :=
      FreeAlgebra.lift R (Sum.elim Φl Φr)
    have hfRel : ∀ {a b : F R L}, Rel B a b → fFree a = fFree b := by
      intro a b hrel
      cases hrel with
      | la x y =>
        apply LinearMap.ext; rintro ⟨c, w⟩; apply Prod.ext
        · simp [fFree, l, Φl]
        · simp [fFree, l, Φl, map_add]
      | ra x y =>
        apply LinearMap.ext; rintro ⟨c, w⟩; apply Prod.ext
        · simp [fFree, r, Φr]
        · simp [fFree, r, Φr, smul_add]
      | ls a x =>
        apply LinearMap.ext; rintro ⟨c, w⟩; apply Prod.ext
        · simp [fFree, l, Φl]
        · simp [fFree, l, Φl, map_smul]
      | rs a x =>
        apply LinearMap.ext; rintro ⟨c, w⟩; apply Prod.ext
        · simp [fFree, r, Φr]
        · simp only [fFree, r, map_smul, FreeAlgebra.lift_ι_apply, Sum.elim_inr,
            LinearMap.smul_apply, Φr, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_snd]
          exact smul_comm c a x
      | ll x y =>
        apply LinearMap.ext; rintro ⟨c, w⟩; apply Prod.ext
        · simp [fFree, l, Φl]
        · simp only [fFree, l, map_sub, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
            Φl, LinearMap.coe_mk, AddHom.coe_mk]
          have h := hleib x y w
          exact eq_sub_of_add_eq h.symm
      | lr x y =>
        apply LinearMap.ext; rintro ⟨c, w⟩; apply Prod.ext
        · simp [fFree, l, r, Φl, Φr]
        · simp [fFree, l, r, Φl, Φr, map_smul]
      | rr x y =>
        apply LinearMap.ext; rintro ⟨c, w⟩; apply Prod.ext
        · simp [fFree, l, r, Φl, Φr]
        · simp [fFree, l, r, Φl, Φr]
    let Φ : U B →ₐ[R] Module.End R (R × L) :=
      RingQuot.liftAlgHom R ⟨fFree, fun _ _ h => hfRel h⟩
    let p : U B →ₗ[R] L :=
      { toFun := fun u => (Φ u (1, 0)).2
        map_add' := fun u w => by simp [map_add]
        map_smul' := fun a u => by simp [map_smul] }
    refine ⟨i, p, fun _ => rfl, ?_, ?_⟩
    · intro x
      change (Φ (RingQuot.mkAlgHom R (Rel B) (r R x)) (1, 0)).2 = x
      simp [Φ, fFree, r, Φr]
    · intro x y
      change RingQuot.mkAlgHom R (Rel B) (r R (B x y)) =
        RingQuot.mkAlgHom R (Rel B) (l R x) * RingQuot.mkAlgHom R (Rel B) (r R y) -
        RingQuot.mkAlgHom R (Rel B) (r R y) * RingQuot.mkAlgHom R (Rel B) (l R x)
      rw [← map_mul, ← map_mul, ← map_sub]
      exact RingQuot.mkAlgHom_rel R (Rel.lr x y)
  · rintro ⟨x, hx⟩ ⟨j, hj_inj, hj_br⟩
    have h0 : j (B x x) = 0 := by
      rw [hj_br x x, sub_self]
    exact hx (hj_inj (h0.trans (map_zero j).symm))

end OMA.P_mo_234331

theorem OMA.solution : type_of% @OMA.S_mo_234331.main :=
  OMA.P_mo_234331.solution
