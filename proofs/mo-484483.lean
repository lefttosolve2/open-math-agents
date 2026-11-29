import OMAStatements.S_mo_484483

open TensorAlgebra OMA.S_mo_484483

private theorem generators_injective {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (I : Ideal (TensorAlgebra k V)) [I.IsTwoSided] (hI : Quadratic I) :
    Function.Injective ((Ideal.Quotient.mkₐ k I).toLinearMap.comp (ι k)) := by
  letI : Module kᵐᵒᵖ V :=
    Module.compHom V (RingEquiv.toOpposite k).symm.toRingHom
  letI : IsCentralScalar k V := ⟨fun _ _ => rfl⟩
  let u : TensorAlgebra k V →ₐ[k] TrivSqZeroExt k V :=
    TensorAlgebra.lift k
      { toFun := TrivSqZeroExt.inr
        map_add' := TrivSqZeroExt.inr_add k
        map_smul' := fun c v => TrivSqZeroExt.inr_smul k c v }
  have hu : quadrics k V ≤ LinearMap.ker u.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change u (ι k x * ι k y) = 0
    rw [map_mul]
    simp [u, TrivSqZeroExt.inr_mul_inr]
  have hle : I ≤ RingHom.ker u.toRingHom := by
    obtain ⟨S, hS, he⟩ := hI
    rw [he]
    apply Ideal.span_le.mpr
    rintro _ ⟨q, hq, a, rfl⟩
    have hq' : u q = 0 := hu (hS hq)
    change u (q * a) = 0
    rw [map_mul, hq', zero_mul]
  let f := Ideal.Quotient.liftₐ I u (fun _ h => hle h)
  intro v w he
  apply TrivSqZeroExt.inr_injective (R := k)
  have hf (v : V) : f (Ideal.Quotient.mkₐ k I (ι k v)) = TrivSqZeroExt.inr v := by
    change (f.comp (Ideal.Quotient.mkₐ k I)) (ι k v) = _
    have hfcomp : f.comp (Ideal.Quotient.mkₐ k I) = u :=
      Ideal.Quotient.liftₐ_comp I u (fun _ h => hle h)
    rw [hfcomp]
    exact TensorAlgebra.lift_ι_apply _ _
  change Ideal.Quotient.mkₐ k I (ι k v) = Ideal.Quotient.mkₐ k I (ι k w) at he
  rw [← hf, ← hf, he]

theorem OMA.solution : type_of% @OMA.S_mo_484483.main := by
  intro k V _ _ _ I J _ _ hI hJ E
  dsimp only
  let qI := Ideal.Quotient.mkₐ k I
  let qJ := Ideal.Quotient.mkₐ k J
  let jI := qI.toLinearMap.comp (ι k)
  let jJ := qJ.toLinearMap.comp (ι k)
  intro hE
  let e : V ≃ₗ[k] V := (LinearEquiv.ofInjective jI (generators_injective I hI)).trans
    ((E.toLinearEquiv.ofSubmodules jI.range jJ.range hE).trans
      (LinearEquiv.ofInjective jJ (generators_injective J hJ)).symm)
  have he (v : V) : jJ (e v) = E (jI v) := by
    simp [e]
  let F := TensorAlgebra.lift k ((ι k).comp e.toLinearMap)
  let G := TensorAlgebra.lift k ((ι k).comp e.symm.toLinearMap)
  have hFG : F.comp G = AlgHom.id k _ := by
    apply TensorAlgebra.hom_ext
    ext v
    simp [F, G]
  have hGF : G.comp F = AlgHom.id k _ := by
    apply TensorAlgebra.hom_ext
    ext v
    simp [F, G]
  let A := AlgEquiv.ofAlgHom F G hFG hGF
  have hA : qJ.comp F = E.toAlgHom.comp qI := by
    apply TensorAlgebra.hom_ext
    ext v
    simpa [F, jI, jJ] using he v
  have hsq (a : TensorAlgebra k V) : qJ (A a) = E (qI a) := DFunLike.congr_fun hA a
  refine ⟨e, A, fun v => ?_, hsq, ?_⟩
  · change F (ι k v) = _
    simp [F]
  · have hc : J.comap A.toRingHom = I := by
      ext a
      change A a ∈ J ↔ a ∈ I
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
      change qJ (A a) = 0 ↔ qI a = 0
      rw [hsq, ← map_zero E, E.injective.eq_iff]
    rw [← hc]
    exact Ideal.map_comap_of_surjective A.toRingHom A.surjective J
