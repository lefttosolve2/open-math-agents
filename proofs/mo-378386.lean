import OMAStatements.S_mo_378386
import Mathlib

open scoped ContDiff

namespace OMA.S_mo_378386

section lift

variable {M A : Type*} [AddCommGroup M] [Module ℝ M] [Semiring A] [Algebra ℝ A]

noncomputable def liftNC (g : M →ₗ[ℝ] A) (hg : ∀ x y, g x * g y = g y * g x) :
    SymmetricAlgebra ℝ M →ₐ[ℝ] A :=
  RingCon.liftₐ (TensorAlgebra.symRingCon ℝ M) (TensorAlgebra.lift ℝ g) (by
    unfold TensorAlgebra.symRingCon
    refine RingCon.ringConGen_le.2 (fun x y h' => ?_)
    induction h' with | mul_comm x y
    rw [RingCon.ker_apply, map_mul, map_mul]
    simp [hg])

lemma liftNC_ι (g : M →ₗ[ℝ] A) (hg : ∀ x y, g x * g y = g y * g x) (v : M) :
    liftNC g hg (SymmetricAlgebra.ι ℝ M v) = g v := by
  simp [liftNC, SymmetricAlgebra.ι]

end lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma smooth_dir {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (w : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x w) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

noncomputable def dirDeriv (w : E) : Module.End ℝ (smoothFunctions E) where
  toFun f := ⟨fun x => fderiv ℝ f.val x w, smooth_dir f.2 w⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    have hf' : ContDiff ℝ ∞ f.val := f.2
    have hg' : ContDiff ℝ ∞ g.val := g.2
    have hf : DifferentiableAt ℝ f.val x := hf'.differentiable (by simp) x
    have hg : DifferentiableAt ℝ g.val x := hg'.differentiable (by simp) x
    show fderiv ℝ (f.val + g.val) x w = fderiv ℝ f.val x w + fderiv ℝ g.val x w
    rw [fderiv_add hf hg]; rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    have hf' : ContDiff ℝ ∞ f.val := f.2
    have hf : DifferentiableAt ℝ f.val x := hf'.differentiable (by simp) x
    show fderiv ℝ (c • f.val) x w = c • fderiv ℝ f.val x w
    rw [fderiv_const_smul hf]; rfl

lemma dirDeriv_apply (w : E) (f : smoothFunctions E) (x : E) :
    (dirDeriv w f).val x = fderiv ℝ f.val x w := rfl

noncomputable def dirDerivL {M : Type*} [AddCommGroup M] [Module ℝ M] (s : M →ₗ[ℝ] E) :
    M →ₗ[ℝ] Module.End ℝ (smoothFunctions E) where
  toFun v := dirDeriv (s v)
  map_add' v w := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext x
    show fderiv ℝ f.val x (s (v + w)) = fderiv ℝ f.val x (s v) + fderiv ℝ f.val x (s w)
    rw [map_add, map_add]
  map_smul' c v := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext x
    show fderiv ℝ f.val x (s (c • v)) = c • fderiv ℝ f.val x (s v)
    rw [map_smul, map_smul]

lemma dirDeriv_comm (v w : E) :
    (dirDeriv v : Module.End ℝ (smoothFunctions E)) * dirDeriv w = dirDeriv w * dirDeriv v := by
  apply LinearMap.ext; intro f; apply Subtype.ext; funext x
  show fderiv ℝ (fun y => fderiv ℝ f.val y w) x v = fderiv ℝ (fun y => fderiv ℝ f.val y v) x w
  have hf : ContDiff ℝ ∞ f.val := f.2
  have hd : DifferentiableAt ℝ (fderiv ℝ f.val) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [fderiv_clm_apply hd (differentiableAt_const w),
    fderiv_clm_apply hd (differentiableAt_const v)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hf.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) v w

lemma dirDerivL_comm {M : Type*} [AddCommGroup M] [Module ℝ M] (s : M →ₗ[ℝ] E) (v w : M) :
    dirDerivL s v * dirDerivL s w = dirDerivL s w * dirDerivL s v :=
  dirDeriv_comm (s v) (s w)

lemma dirDerivL_apply {M : Type*} [AddCommGroup M] [Module ℝ M] (s : M →ₗ[ℝ] E) (v : M)
    (f : smoothFunctions E) (x : E) :
    (dirDerivL s v f).val x = fderiv ℝ f.val x (s v) := rfl

end OMA.S_mo_378386

theorem OMA.solution : type_of% @OMA.S_mo_378386.main := by
  intro E _ _ F s _
  refine ⟨OMA.S_mo_378386.liftNC (OMA.S_mo_378386.dirDerivL s)
    (OMA.S_mo_378386.dirDerivL_comm s), ?_, ?_⟩
  · intro v f x
    rw [OMA.S_mo_378386.liftNC_ι, OMA.S_mo_378386.dirDerivL_apply]
  · intro D' hD'
    apply AlgHom.ext
    intro a
    induction a using SymmetricAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
    | ι v =>
      rw [OMA.S_mo_378386.liftNC_ι]
      apply LinearMap.ext; intro f; apply Subtype.ext; funext x
      rw [hD', OMA.S_mo_378386.dirDerivL_apply]
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
