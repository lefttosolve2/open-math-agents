import OMAStatements.S_mo_378386

namespace OMA.P_mo_378386

open OMA.S_mo_378386
open scoped ContDiff

theorem solution : type_of% @OMA.S_mo_378386.main := by
  intro E _ _ F sectionMap _
  have hdir_smooth : ∀ (f : smoothFunctions E) (u : E),
      ContDiff ℝ ∞ (fun x => fderiv ℝ f.val x u) := by
    intro f u
    have hf : ContDiff ℝ ∞ f.val := f.property
    have hfd : ContDiff ℝ ∞ (fderiv ℝ f.val) := hf.fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp hfd
  let dirOp : E → Module.End ℝ (smoothFunctions E) := fun u =>
    { toFun := fun f => ⟨fun x => fderiv ℝ f.val x u, hdir_smooth f u⟩
      map_add' := fun f g => by
        ext x
        have hf : DifferentiableAt ℝ f.val x :=
          ((show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp)).differentiableAt
        have hg : DifferentiableAt ℝ g.val x :=
          ((show ContDiff ℝ ∞ g.val from g.property).differentiable (by simp)).differentiableAt
        change fderiv ℝ (f.val + g.val) x u = fderiv ℝ f.val x u + fderiv ℝ g.val x u
        rw [fderiv_add hf hg, add_apply]
      map_smul' := fun c f => by
        ext x
        have hf : DifferentiableAt ℝ f.val x :=
          ((show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp)).differentiableAt
        change fderiv ℝ (c • f.val) x u = c * fderiv ℝ f.val x u
        rw [fderiv_const_smul hf, smul_apply, smul_eq_mul] }
  let L : (E ⧸ F) →ₗ[ℝ] Module.End ℝ (smoothFunctions E) :=
    { toFun := fun v => dirOp (sectionMap v)
      map_add' := fun v w => by
        ext f x
        change fderiv ℝ f.val x (sectionMap (v + w)) =
          fderiv ℝ f.val x (sectionMap v) + fderiv ℝ f.val x (sectionMap w)
        rw [map_add, map_add]
      map_smul' := fun c v => by
        ext f x
        change fderiv ℝ f.val x (sectionMap (c • v)) = c * fderiv ℝ f.val x (sectionMap v)
        rw [map_smul, map_smul, smul_eq_mul] }
  have hcomm : ∀ v w : E ⧸ F, L v * L w = L w * L v := by
    intro v w
    ext f x
    change fderiv ℝ (fun y => fderiv ℝ f.val y (sectionMap w)) x (sectionMap v) =
      fderiv ℝ (fun y => fderiv ℝ f.val y (sectionMap v)) x (sectionMap w)
    have hf : ContDiff ℝ ∞ f.val := f.property
    have hfd : ContDiff ℝ ∞ (fderiv ℝ f.val) := hf.fderiv_right (by simp)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f.val) x :=
      (hfd.differentiable (by simp)).differentiableAt
    have heq : ∀ u₁ u₂ : E,
        fderiv ℝ (fun y => fderiv ℝ f.val y u₂) x u₁ = fderiv ℝ (fderiv ℝ f.val) x u₁ u₂ := by
      intro u₁ u₂
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ u₂).hasFDerivAt.comp x hfd_diff.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ u₂) ∘ (fderiv ℝ f.val)) x u₁ = _
      rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [heq (sectionMap v) (sectionMap w), heq (sectionMap w) (sectionMap v)]
    have hle : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top
    exact (hf.contDiffAt.isSymmSndFDerivAt hle).eq (sectionMap v) (sectionMap w)
  let A : Subalgebra ℝ (Module.End ℝ (smoothFunctions E)) := Algebra.adjoin ℝ (Set.range L)
  have hA_comm : ∀ x y : A, x * y = y * x := by
    intro x y
    ext1
    change (x : Module.End ℝ (smoothFunctions E)) * (y : Module.End ℝ (smoothFunctions E)) =
      (y : Module.End ℝ (smoothFunctions E)) * (x : Module.End ℝ (smoothFunctions E))
    refine Algebra.adjoin_induction (p := fun a _ =>
        a * (y : Module.End ℝ (smoothFunctions E)) = (y : Module.End ℝ (smoothFunctions E)) * a)
      ?_ ?_ ?_ ?_ x.property
    · rintro _ ⟨v, rfl⟩
      refine Algebra.adjoin_induction (p := fun b _ => L v * b = b * L v) ?_ ?_ ?_ ?_ y.property
      · rintro _ ⟨w, rfl⟩; exact hcomm v w
      · intro r; exact (Algebra.commutes r (L v)).symm
      · intro a b _ _ ha hb; rw [mul_add, add_mul, ha, hb]
      · intro a b _ _ ha hb; rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
    · intro r; exact Algebra.commutes r _
    · intro a b _ _ ha hb; rw [add_mul, mul_add, ha, hb]
    · intro a b _ _ ha hb; rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  let _ : CommSemiring A := { (inferInstance : Semiring A) with mul_comm := hA_comm }
  let L_A : (E ⧸ F) →ₗ[ℝ] A :=
    { toFun := fun v => ⟨L v, Algebra.subset_adjoin ⟨v, rfl⟩⟩
      map_add' := fun v w => by ext1; exact map_add L v w
      map_smul' := fun c v => by ext1; exact map_smul L c v }
  let D : SymmetricAlgebra ℝ (E ⧸ F) →ₐ[ℝ] Module.End ℝ (smoothFunctions E) :=
    A.val.comp (SymmetricAlgebra.lift L_A)
  refine ⟨D, ?_, ?_⟩
  · intro v f x
    change ((A.val (SymmetricAlgebra.lift L_A (SymmetricAlgebra.ι ℝ (E ⧸ F) v))) f).val x = _
    rw [SymmetricAlgebra.lift_ι_apply]
    rfl
  · intro D' hD'
    have hι : ∀ v : E ⧸ F, D' (SymmetricAlgebra.ι ℝ (E ⧸ F) v) = D (SymmetricAlgebra.ι ℝ (E ⧸ F) v) := by
      intro v
      ext f x
      rw [hD' v f x]
      change fderiv ℝ f.val x (sectionMap v) =
        ((A.val (SymmetricAlgebra.lift L_A (SymmetricAlgebra.ι ℝ (E ⧸ F) v))) f).val x
      rw [SymmetricAlgebra.lift_ι_apply]
      rfl
    let q : TensorAlgebra ℝ (E ⧸ F) →ₐ[ℝ] SymmetricAlgebra ℝ (E ⧸ F) :=
      { (TensorAlgebra.symRingCon ℝ (E ⧸ F)).mk' with
        commutes' := fun _ => rfl }
    have hcomp : D'.comp q = D.comp q := by
      apply TensorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      change D' (SymmetricAlgebra.ι ℝ (E ⧸ F) v) = D (SymmetricAlgebra.ι ℝ (E ⧸ F) v)
      exact hι v
    apply AlgHom.ext
    intro x
    induction x using Quotient.inductionOn' with
    | h t => exact congrArg (fun φ : TensorAlgebra ℝ (E ⧸ F) →ₐ[ℝ] _ => φ t) hcomp

end OMA.P_mo_378386

theorem OMA.solution : type_of% @OMA.S_mo_378386.main :=
  OMA.P_mo_378386.solution
