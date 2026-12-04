import OMAStatements.S_mo_378386
import Mathlib

namespace OMA.X_mo_378386
open OMA.S_mo_378386
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_dir (f : smoothFunctions E) (w : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f.val x w) := by
  have hf : ContDiff ℝ ∞ f.val := f.2
  exact (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

noncomputable def Dop (w : E) : Module.End ℝ (smoothFunctions E) where
  toFun f := ⟨fun x => fderiv ℝ f.val x w, smooth_dir f w⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    have hf : ContDiff ℝ ∞ f.val := f.2
    have hg : ContDiff ℝ ∞ g.val := g.2
    show fderiv ℝ (f.val + g.val) x w = fderiv ℝ f.val x w + fderiv ℝ g.val x w
    rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    have hf : ContDiff ℝ ∞ f.val := f.2
    show fderiv ℝ (c • f.val) x w = c * fderiv ℝ f.val x w
    rw [fderiv_const_smul (hf.differentiable (by simp) x)]
    rfl

theorem Dop_apply (w : E) (f : smoothFunctions E) (x : E) :
    ((Dop w) f).val x = fderiv ℝ f.val x w := rfl

noncomputable def DopL : E →ₗ[ℝ] Module.End ℝ (smoothFunctions E) where
  toFun := Dop
  map_add' u w := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext x
    show fderiv ℝ f.val x (u + w) = fderiv ℝ f.val x u + fderiv ℝ f.val x w
    exact map_add _ _ _
  map_smul' c u := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext x
    show fderiv ℝ f.val x (c • u) = c * fderiv ℝ f.val x u
    exact map_smul _ _ _

theorem Dop_comm (u w : E) : Dop u * Dop w = Dop w * Dop u := by
  apply LinearMap.ext; intro f; apply Subtype.ext; funext x
  have hf : ContDiff ℝ ∞ f.val := f.2
  show fderiv ℝ (fun y => fderiv ℝ f.val y w) x u = fderiv ℝ (fun y => fderiv ℝ f.val y u) x w
  have hd : DifferentiableAt ℝ (fderiv ℝ f.val) x :=
    (hf.fderiv_right (m := ∞) le_rfl).differentiable (by simp) x
  rw [fderiv_clm_apply hd (differentiableAt_const w), fderiv_clm_apply hd (differentiableAt_const u)]
  have hsym := ((hf.contDiffAt (x := x)).isSymmSndFDerivAt (n := ∞) (by simp; exact WithTop.coe_le_coe.mpr le_top)) u w
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply]
  exact hsym

end OMA.X_mo_378386

open OMA.X_mo_378386 OMA.S_mo_378386 in
theorem OMA.solution : type_of% @OMA.S_mo_378386.main := by
  intro E _ _ F sec _
  let L : (E ⧸ F) →ₗ[ℝ] Module.End ℝ (smoothFunctions E) := DopL.comp sec
  let s : Set (Module.End ℝ (smoothFunctions E)) := Set.range L
  have hcomm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
    rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩
    exact Dop_comm _ _
  letI : CommSemiring (Algebra.adjoin ℝ s) := Algebra.adjoinCommSemiringOfComm ℝ hcomm
  let L' : (E ⧸ F) →ₗ[ℝ] Algebra.adjoin ℝ s :=
    { toFun := fun v => ⟨L v, Algebra.subset_adjoin ⟨v, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (map_add L a b)
      map_smul' := fun c a => Subtype.ext (map_smul L c a) }
  let D : SymmetricAlgebra ℝ (E ⧸ F) →ₐ[ℝ] Module.End ℝ (smoothFunctions E) :=
    (Algebra.adjoin ℝ s).val.comp (SymmetricAlgebra.lift L')
  have hD : ∀ v, D (SymmetricAlgebra.ι ℝ (E ⧸ F) v) = L v := by
    intro v
    simp only [D, AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply]
    rfl
  refine ⟨D, fun v f x => by rw [hD]; rfl, ?_⟩
  intro D' hD'
  have hι : ∀ v, D' (SymmetricAlgebra.ι ℝ (E ⧸ F) v) = D (SymmetricAlgebra.ι ℝ (E ⧸ F) v) := by
    intro v
    apply LinearMap.ext; intro f; apply Subtype.ext; funext x
    rw [hD' v f x, hD]; rfl
  apply AlgHom.ext
  intro a
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
  | ι x => exact hι x
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
