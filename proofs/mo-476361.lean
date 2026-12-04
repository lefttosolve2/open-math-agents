import OMAStatements.S_mo_476361
import Mathlib

namespace OMA.X_mo_476361

open MeasureTheory Filter Topology Set NormedSpace
open scoped InnerProductSpace

lemma double_dual_surjective (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (inclusionInDoubleDualWeak ℝ H) := by
  intro F
  let J : H →L[ℝ] StrongDual ℝ H :=
    (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
  let L : StrongDual ℝ H := ((StrongDual.toWeakDual (𝕜 := ℝ) (E := StrongDual ℝ H)).symm F).comp J
  refine ⟨toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm L), ?_⟩
  apply (StrongDual.toWeakDual (𝕜 := ℝ) (E := StrongDual ℝ H)).symm.injective
  ext f
  obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
  change ⟪x, (InnerProductSpace.toDual ℝ H).symm L⟫_ℝ = F (J x)
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rfl

end OMA.X_mo_476361

open OMA.X_mo_476361 MeasureTheory Filter Topology Set NormedSpace

theorem OMA.solution : type_of% @OMA.S_mo_476361.main := by
  intro X _ μ _ p Y hY hconv
  let H := Lp (EuclideanSpace ℝ (Fin p)) 2 μ
  let S : Set H := {f | ∀ᵐ x ∂μ, f x ∈ Y}
  have hclosed : IsClosed S := IsSeqClosed.isClosed (fun f g hf hlim => by
    obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have ha (n : ℕ) : ∀ᵐ x ∂μ, f (φ n) x ∈ Y := hf (φ n)
    filter_upwards [ae_all_iff.mpr ha, hφ] with x hx ht
    exact hY.isClosed.mem_of_tendsto ht (Eventually.of_forall hx))
  have hconvS : Convex ℝ S := by
    intro f hf g hg a b ha hb hab
    change ∀ᵐ x ∂μ, (a • f + b • g) x ∈ Y
    filter_upwards [hf, hg, Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f,
      Lp.coeFn_smul b g] with x hfx hgx hadd hfa hgb
    rw [hadd, Pi.add_apply, hfa, hgb, Pi.smul_apply, Pi.smul_apply]
    exact hconv hfx hgx ha hb hab
  have hbounded : Bornology.IsBounded S := by
    obtain ⟨C, hC⟩ := hY.isBounded.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨measureUnivNNReal μ ^ (2 : ℝ)⁻¹ * max C 0, ?_⟩
    intro f hf
    have hf' : ∀ᵐ x ∂μ, f x ∈ Y := hf
    have ha : ∀ᵐ x ∂μ, ‖f x‖ ≤ max C 0 := hf'.mono (fun x hx => (hC (f x) hx).trans (le_max_left _ _))
    simpa using Lp.norm_le_of_ae_bound (le_max_right C 0) ha
  have hw : closure ((toWeakSpace ℝ H) '' S) = (toWeakSpace ℝ H) '' S := by
    rw [← hconvS.toWeakSpace_closure ℝ, hclosed.closure_eq]
  change IsCompact ((toWeakSpace ℝ H) '' S)
  rw [← hw]
  apply isCompact_closure_of_isBounded
  · rwa [Set.preimage_image_eq _ (toWeakSpace ℝ H).injective]
  · rw [(double_dual_surjective H).range_eq]
    exact subset_univ _
