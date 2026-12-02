import OMAStatements.S_mo_476361
import Mathlib

namespace Mo476361

open MeasureTheory

theorem refl_surj (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ H) := by
  intro Φ
  have hbound : ∀ x : H, ‖(WeakDual.toStrongDual Φ) (InnerProductSpace.toDual ℝ H x)‖
      ≤ ‖WeakDual.toStrongDual Φ‖ * ‖x‖ := by
    intro x
    have h1 := (WeakDual.toStrongDual Φ).le_opNorm (InnerProductSpace.toDual ℝ H x)
    rw [LinearIsometryEquiv.norm_map] at h1
    exact h1
  let ψ : H →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun x => (WeakDual.toStrongDual Φ) (InnerProductSpace.toDual ℝ H x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by
        rw [LinearIsometryEquiv.map_smulₛₗ, map_smul]
        simp }
    ‖WeakDual.toStrongDual Φ‖ hbound
  have hψ : ∀ x : H, ψ x = (WeakDual.toStrongDual Φ) (InnerProductSpace.toDual ℝ H x) :=
    fun x => rfl
  refine ⟨toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm ψ), ?_⟩
  apply DFunLike.ext
  intro f
  have hincl : (NormedSpace.inclusionInDoubleDualWeak ℝ H
      (toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm ψ))) f
      = f ((InnerProductSpace.toDual ℝ H).symm ψ) := rfl
  have hf : f = InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm f) :=
    ((InnerProductSpace.toDual ℝ H).apply_symm_apply f).symm
  have h2 : Φ f = ψ ((InnerProductSpace.toDual ℝ H).symm f) := by
    rw [hψ, ← hf]
    rfl
  have h3 : f ((InnerProductSpace.toDual ℝ H).symm ψ)
      = inner ℝ ((InnerProductSpace.toDual ℝ H).symm f) ((InnerProductSpace.toDual ℝ H).symm ψ) :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := f)).symm
  have h4 : ψ ((InnerProductSpace.toDual ℝ H).symm f)
      = inner ℝ ((InnerProductSpace.toDual ℝ H).symm ψ) ((InnerProductSpace.toDual ℝ H).symm f) :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := ψ)).symm
  rw [hincl, h2, h4, h3]
  exact real_inner_comm _ _

theorem s_convex {X : Type} [MeasurableSpace X] (μ : Measure X) (p : ℕ)
    (Y : Set (EuclideanSpace ℝ (Fin p))) (hY : Convex ℝ Y) :
    Convex ℝ {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y} := by
  intro f hf g hg a b ha hb hab
  show ∀ᵐ x ∂μ, (a • f + b • g) x ∈ Y
  filter_upwards [hf, hg, Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g]
    with x hfx hgx h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply]
  exact hY hfx hgx ha hb hab

theorem s_closed {X : Type} [MeasurableSpace X] (μ : Measure X) (p : ℕ)
    (Y : Set (EuclideanSpace ℝ (Fin p))) (hY : IsClosed Y) :
    IsClosed {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y} := by
  apply isClosed_of_closure_subset
  intro f hf
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hf
  have hmeas := MeasureTheory.tendstoInMeasure_of_tendsto_Lp hlim
  obtain ⟨ns, _, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ i, u (ns i) x ∈ Y := ae_all_iff.mpr (fun i => hu (ns i))
  show ∀ᵐ x ∂μ, f x ∈ Y
  filter_upwards [hae, hall] with x hx hxi
  exact hY.mem_of_tendsto hx (Filter.Eventually.of_forall hxi)

theorem s_bdd {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (p : ℕ)
    (Y : Set (EuclideanSpace ℝ (Fin p))) (hY : Bornology.IsBounded Y) :
    Bornology.IsBounded {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y} := by
  obtain ⟨R, hR⟩ := hY.exists_norm_le
  rw [isBounded_iff_forall_norm_le]
  refine ⟨_, fun f hf => Lp.norm_le_of_ae_bound (le_max_right R 0) ?_⟩
  have hf' : ∀ᵐ x ∂μ, f x ∈ Y := hf
  filter_upwards [hf'] with x hx
  exact (hR _ hx).trans (le_max_left R 0)

theorem main' (X : Type) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (p : ℕ) (Y : Set (EuclideanSpace ℝ (Fin p))) (hYc : IsCompact Y) (hYconv : Convex ℝ Y) :
    IsCompact ((toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ)) ''
      {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y}) := by
  have hcl := s_closed μ p Y hYc.isClosed
  have hconv := s_convex μ p Y hYconv
  have hbd := s_bdd μ p Y hYc.isBounded
  have hwc : closure ((toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ)) ''
      {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y})
      = (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ)) ''
      {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y} := by
    rw [← hconv.toWeakSpace_closure (𝕜 := ℝ), hcl.closure_eq]
  rw [← hwc]
  apply NormedSpace.isCompact_closure_of_isBounded
  · rw [Set.preimage_image_eq _ (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ)).injective]
    exact hbd
  · rw [(refl_surj (Lp (EuclideanSpace ℝ (Fin p)) 2 μ)).range_eq]
    exact Set.subset_univ _

end Mo476361

theorem OMA.solution : type_of% @OMA.S_mo_476361.main := fun X _ μ _ p Y hYc hYconv => Mo476361.main' X μ p Y hYc hYconv
