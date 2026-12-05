import OMAStatements.S_mo_476361
import Mathlib

namespace OMAAux476361

open MeasureTheory Filter Topology

section Sets

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  (p : ℕ) (Y : Set (EuclideanSpace ℝ (Fin p)))

lemma S_closed (hY : IsClosed Y) :
    IsClosed {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y} := by
  apply IsSeqClosed.isClosed
  intro u f hu huf
  have h1 : TendstoInMeasure μ (fun n => (u n : X → EuclideanSpace ℝ (Fin p))) atTop f :=
    tendstoInMeasure_of_tendsto_Lp huf
  obtain ⟨ns, _, hae⟩ := h1.exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ n, u n x ∈ Y := ae_all_iff.mpr hu
  filter_upwards [hae, hall] with x hx hx2
  exact hY.mem_of_tendsto hx (Eventually.of_forall fun n => hx2 (ns n))

lemma S_convex (hY : Convex ℝ Y) :
    Convex ℝ {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y} := by
  intro f hf g hg a b ha hb hab
  filter_upwards [hf, hg, Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g]
    with x h1 h2 h3 h4 h5
  rw [h3, Pi.add_apply, h4, h5]
  exact hY h1 h2 ha hb hab

lemma S_bounded (hY : Bornology.IsBounded Y) :
    ∃ R : ℝ, {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y} ⊆
      Metric.closedBall 0 R := by
  obtain ⟨C, hC⟩ := hY.exists_norm_le
  refine ⟨(measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹ * max C 0, ?_⟩
  intro f hf
  rw [mem_closedBall_zero_iff]
  apply Lp.norm_le_of_ae_bound (le_max_right _ _)
  filter_upwards [hf] with x hx
  exact (hC _ hx).trans (le_max_left _ _)

end Sets

section Hilbert

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma weak_compact_ball (R : ℝ) :
    ∃ C : Set (WeakSpace ℝ H), IsCompact C ∧
      (toWeakSpace ℝ H) '' Metric.closedBall (0 : H) R ⊆ C := by
  let T : WeakDual ℝ H → WeakSpace ℝ H := fun φ =>
    toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ))
  have hT : Continuous T := by
    apply WeakBilin.continuous_of_continuous_eval
    intro l
    have : (fun φ : WeakDual ℝ H => (topDualPairing ℝ H).flip (T φ) l) =
        fun φ : WeakDual ℝ H => φ ((InnerProductSpace.toDual ℝ H).symm l) := by
      funext φ
      show l ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ)) =
        (WeakDual.toStrongDual φ) ((InnerProductSpace.toDual ℝ H).symm l)
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := l), real_inner_comm,
        InnerProductSpace.toDual_symm_apply]
    rw [this]
    exact WeakDual.eval_continuous _
  have hc : IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R) :=
    WeakDual.isCompact_closedBall 0 R
  refine ⟨T '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R),
    hc.image hT, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H x), ?_, ?_⟩
  · show InnerProductSpace.toDual ℝ H x ∈ Metric.closedBall (0 : StrongDual ℝ H) R
    rw [mem_closedBall_zero_iff] at hx ⊢
    rwa [LinearIsometryEquiv.norm_map]
  · show toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm (InnerProductSpace.toDual ℝ H x)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]

end Hilbert

end OMAAux476361

theorem OMA.solution : type_of% @OMA.S_mo_476361.main := by
  intro X _ μ _ p Y hYc hYconv
  obtain ⟨R, hR⟩ := OMAAux476361.S_bounded μ p Y hYc.isBounded
  obtain ⟨C, hC, hsub⟩ := OMAAux476361.weak_compact_ball
    (MeasureTheory.Lp (EuclideanSpace ℝ (Fin p)) 2 μ) R
  have hclosed := OMAAux476361.S_closed μ p Y hYc.isClosed
  have hconv := OMAAux476361.S_convex μ p Y hYconv
  have hcl : IsClosed ((toWeakSpace ℝ (MeasureTheory.Lp (EuclideanSpace ℝ (Fin p)) 2 μ)) ''
      {f : MeasureTheory.Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y}) := by
    rw [← closure_eq_iff_isClosed, ← hconv.toWeakSpace_closure ℝ, hclosed.closure_eq]
  exact hC.of_isClosed_subset hcl ((Set.image_mono hR).trans hsub)
