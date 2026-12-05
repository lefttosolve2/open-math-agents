import OMAStatements.S_mo_378386

open scoped ContDiff

namespace OMA.S_mo_378386

lemma smooth_dir {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (w : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x w) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

noncomputable def dirOp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E) :
    Module.End ℝ (smoothFunctions E) where
  toFun f := ⟨fun x => fderiv ℝ f.val x w, smooth_dir f.2 w⟩
  map_add' f g := by
    ext x
    have hf : ContDiff ℝ ∞ f.val := f.2
    have hg : ContDiff ℝ ∞ g.val := g.2
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [fderiv_add (hf.differentiable (by simp)).differentiableAt
        (hg.differentiable (by simp)).differentiableAt]
    rfl
  map_smul' c f := by
    ext x
    have hf : ContDiff ℝ ∞ f.val := f.2
    simp only [SetLike.val_smul, RingHom.id_apply, Pi.smul_apply]
    rw [fderiv_const_smul (hf.differentiable (by simp)).differentiableAt]
    rfl

noncomputable def dirLin (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗ[ℝ] Module.End ℝ (smoothFunctions E) where
  toFun := dirOp
  map_add' v w := by
    ext f x; simp [dirOp]
  map_smul' c v := by
    ext f x; simp [dirOp]

lemma dirLin_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E)
    (f : smoothFunctions E) (x : E) : (dirLin E w f).val x = fderiv ℝ f.val x w := rfl

lemma dirLin_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v w : E) :
    dirLin E v * dirLin E w = dirLin E w * dirLin E v := by
  ext f x
  have hf : ContDiff ℝ ∞ f.val := f.2
  simp only [Module.End.mul_apply, dirLin_apply]
  have hd : ∀ u : E, (fun y => fderiv ℝ f.val y u) = fun y => (fderiv ℝ f.val y) u := fun _ => rfl
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f.val) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  change fderiv ℝ (fun y => fderiv ℝ f.val y w) x v = fderiv ℝ (fun y => fderiv ℝ f.val y v) x w
  rw [fderiv_clm_apply hdiff (differentiableAt_const _),
    fderiv_clm_apply hdiff (differentiableAt_const _)]
  simp
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq v w


lemma comm_range {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type}
    [AddCommGroup M] [Module ℝ M] (σ : M →ₗ[ℝ] E) :
    ∀ a ∈ Set.range ((dirLin E).comp σ), ∀ b ∈ Set.range ((dirLin E).comp σ), a * b = b * a := by
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  exact dirLin_comm _ _

lemma symRingCon_le_ker {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type}
    [AddCommGroup M] [Module ℝ M] (σ : M →ₗ[ℝ] E) :
    TensorAlgebra.symRingCon ℝ M ≤
      RingCon.ker (TensorAlgebra.lift ℝ ((dirLin E).comp σ)).toRingHom := by
  unfold TensorAlgebra.symRingCon
  refine RingCon.ringConGen_le.2 (fun x y h' => ?_)
  induction h' with | mul_comm x y
  rw [RingCon.ker_apply]
  simp [dirLin_comm]

noncomputable def Dhom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type}
    [AddCommGroup M] [Module ℝ M] (σ : M →ₗ[ℝ] E) :
    SymmetricAlgebra ℝ M →ₐ[ℝ] Module.End ℝ (smoothFunctions E) :=
  RingCon.liftₐEquiv (TensorAlgebra.symRingCon ℝ M) ⟨TensorAlgebra.lift ℝ ((dirLin E).comp σ), symRingCon_le_ker σ⟩

lemma Dhom_ι {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type}
    [AddCommGroup M] [Module ℝ M] (σ : M →ₗ[ℝ] E) (v : M) :
    Dhom σ (SymmetricAlgebra.ι ℝ M v) = dirLin E (σ v) := by
  change (TensorAlgebra.lift ℝ ((dirLin E).comp σ)) (TensorAlgebra.ι ℝ v) = _
  simp

end OMA.S_mo_378386

theorem OMA.solution : type_of% @OMA.S_mo_378386.main := by
  intro E _ _ F σ _
  refine ⟨OMA.S_mo_378386.Dhom σ, ?_, ?_⟩
  · intro v f x
    rw [OMA.S_mo_378386.Dhom_ι]; rfl
  · intro D hD
    have key : D.comp (SymmetricAlgebra.algHom ℝ (E ⧸ F)) =
        (OMA.S_mo_378386.Dhom σ).comp (SymmetricAlgebra.algHom ℝ (E ⧸ F)) := by
      apply TensorAlgebra.hom_ext
      apply LinearMap.ext; intro v
      apply LinearMap.ext; intro f
      apply Subtype.ext; funext x
      have h1 := hD v f x
      have h2 : SymmetricAlgebra.algHom ℝ (E ⧸ F) (TensorAlgebra.ι ℝ v) =
          SymmetricAlgebra.ι ℝ (E ⧸ F) v := rfl
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.comp_apply, h2]
      rw [h1, OMA.S_mo_378386.Dhom_ι]; rfl
    apply AlgHom.ext; intro a
    obtain ⟨t, rfl⟩ := SymmetricAlgebra.algHom_surjective ℝ (E ⧸ F) a
    exact congrArg (fun φ => φ t) key
