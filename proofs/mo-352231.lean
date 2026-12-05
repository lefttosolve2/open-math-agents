import OMAStatements.S_mo_352231

open TopologicalSpace Cardinal OMA.S_mo_352231
open scoped Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_352231.main := by
  intro X Y _ _
  let e : C(X, Y) ≃ (Σ P : Opens Y → Opens X, ∀ x : X, profileFiber P x) := by
    refine {
      toFun := fun f => ⟨Opens.comap f, fun x => ⟨f x, fun _ => Iff.rfl⟩⟩
      invFun := fun ⟨P, f⟩ => ⟨fun x => (f x).val, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
    · rw [continuous_def]
      intro U hU
      have hpre : (fun x => (f x).val) ⁻¹' U = (P ⟨U, hU⟩ : Set X) := by
        ext x
        exact (f x).property ⟨U, hU⟩
      rw [hpre]
      exact (P ⟨U, hU⟩).isOpen
    · intro f
      ext x
      rfl
    · rintro ⟨P, f⟩
      have hp : ∀ U : Opens Y,
          {x | (f x).val ∈ U} = (P U : Set X) := by
        intro U
        ext x
        exact (f x).property U
      apply Sigma.ext
      · funext U
        exact Opens.ext (hp U)
      · apply Function.hfunext rfl
        intro x y hxy
        cases hxy
        let g : {z : Y // ∀ U : Opens Y, z ∈ U ↔ (f x).val ∈ U} :=
          ⟨(f x).val, fun _ => Iff.rfl⟩
        change HEq g (f x)
        have hp' (z : Y) : (∀ U : Opens Y, z ∈ U ↔ (f x).val ∈ U) ↔
            (∀ U : Opens Y, z ∈ U ↔ x ∈ P U) :=
          forall_congr' (fun U => by rw [(f x).property U])
        exact (Subtype.heq_iff_coe_eq hp').mpr (show g.val = (f x).val from rfl)
  rw [Cardinal.mk_congr e, Cardinal.mk_sigma]
  simp_rw [Cardinal.mk_pi]
