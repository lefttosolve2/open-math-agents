import OMAStatements.S_mo_250188

namespace OMA.S_mo_250188
variable {A G : Type*} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G] {φ : G →* MulAut A}

private def pack (f : Cocycles φ) : Sections φ :=
  ⟨MonoidHom.mk' (fun g => (⟨f.val g, g⟩ : A ⋊[φ] G)) (fun g h => SemidirectProduct.ext (f.property.2 g h) rfl), fun _ => rfl, f.property.1⟩

private def unpack (s : Sections φ) : Cocycles φ :=
  ⟨fun g => (s.val g).left, s.property.2, fun g h => by
    have he := congrArg SemidirectProduct.left (s.val.map_mul g h)
    exact he.trans (by rw [SemidirectProduct.mul_left, s.property.1 g])⟩

private theorem conj_left (a : A) (x : A ⋊[φ] G) :
    (SemidirectProduct.inl a * x * (SemidirectProduct.inl a)⁻¹).left = a * x.left * φ x.right a⁻¹ := by
  rw [← map_inv]
  simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right]

private theorem pack_rel {f h : Cocycles φ} (r : CocycleRelated φ f h) : SectionRelated φ (pack f) (pack h) := by
  obtain ⟨a, ha⟩ := r
  refine ⟨a, fun g => SemidirectProduct.ext ?_ ?_⟩
  · rw [conj_left]; exact ha g
  · rw [← map_inv]; simp [SemidirectProduct.mul_right, pack]

private theorem unpack_rel {s t : Sections φ} (r : SectionRelated φ s t) : CocycleRelated φ (unpack s) (unpack t) := by
  obtain ⟨a, ha⟩ := r
  refine ⟨a, fun g => ?_⟩
  change (t.val g).left = a * (s.val g).left * φ g a⁻¹
  rw [ha g, conj_left, s.property.1]

private theorem pack_eq (f : Cocycles φ) (s : Sections φ) (h : ∀ g, (s.val g).left = f.val g) : pack f = s := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  exact SemidirectProduct.ext (h g).symm (s.property.1 g).symm

end OMA.S_mo_250188

open OMA.S_mo_250188 in
theorem OMA.solution : type_of% @OMA.S_mo_250188.main := by
  intro A G _ _ _ _ φ
  let e : Quot (CocycleRelated φ) ≃ Quot (SectionRelated φ) :=
    { toFun := Quot.map pack (fun {_ _} r => pack_rel r)
      invFun := Quot.map unpack (fun {_ _} r => unpack_rel r)
      left_inv := by intro q; induction q using Quot.ind with | _ f => rfl
      right_inv := by
        intro q
        induction q using Quot.ind with
        | _ s => exact congrArg (Quot.mk _) (pack_eq (unpack s) s (fun _ => rfl)) }
  refine ⟨e, ?_, ?_⟩
  · exact congrArg (Quot.mk _) (pack_eq (trivialCocycle φ) (standardSection φ) (fun _ => rfl))
  · intro f s h
    exact congrArg (Quot.mk _) (pack_eq f s h)
