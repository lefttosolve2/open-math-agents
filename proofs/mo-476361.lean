import OMAStatements.S_mo_476361

open MeasureTheory Filter Set
open scoped Topology ENNReal RealInnerProductSpace
namespace D7Weak

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma bidual_onto : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro φ
  let ψ : StrongDual ℝ H := φ.comp
    (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
  let x : H := (InnerProductSpace.toDual ℝ H).symm ψ
  refine ⟨x, ?_⟩
  ext L
  obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective L
  have hx : InnerProductSpace.toDual ℝ H x = ψ :=
    (InnerProductSpace.toDual ℝ H).apply_symm_apply ψ
  have hy := congrArg (fun f : StrongDual ℝ H => f y) hx
  change inner ℝ x y = φ (InnerProductSpace.toDual ℝ H y) at hy
  change inner ℝ y x = φ (InnerProductSpace.toDual ℝ H y)
  simpa only [real_inner_comm] using hy

lemma weak_bidual_onto : Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ H) := by
  intro φ
  obtain ⟨x, hx⟩ := bidual_onto (H := H) (StrongDual.toWeakDual.symm φ)
  refine ⟨toWeakSpace ℝ H x, ?_⟩
  apply StrongDual.toWeakDual.symm.injective
  change NormedSpace.inclusionInDoubleDual ℝ H x = StrongDual.toWeakDual.symm φ
  exact hx

lemma weak_compact {S : Set H} (hS : IsClosed S) (hC : Convex ℝ S)
    (hB : Bornology.IsBounded S) : IsCompact (toWeakSpace ℝ H '' S) := by
  have hp : (toWeakSpace ℝ H) ⁻¹' (toWeakSpace ℝ H '' S) = S := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      have hxy := (toWeakSpace ℝ H).injective he
      simpa only [hxy] using hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hr : Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ H) = univ :=
    Set.range_eq_univ.mpr weak_bidual_onto
  have hc := NormedSpace.isCompact_closure_of_isBounded ℝ H (toWeakSpace ℝ H '' S)
    (by rw [hp]; exact hB) (by rw [hr]; exact subset_univ _)
  rw [← hC.toWeakSpace_closure ℝ, hS.closure_eq] at hc
  exact hc

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

def values (Y : Set H) : Set (Lp H 2 μ) := {f | ∀ᵐ x ∂μ, f x ∈ Y}

lemma values_closed {Y : Set H} (hY : IsClosed Y) : IsClosed (values μ Y) := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hfg
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.mpr hf] with x hx hmem
  exact hY.mem_of_tendsto hx (Eventually.of_forall (fun n => hmem (ns n)))

lemma values_convex {Y : Set H} (hY : Convex ℝ Y) : Convex ℝ (values μ Y) := by
  intro f hf g hg a b ha hb hab
  filter_upwards [hf, hg, Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f,
    Lp.coeFn_smul b g] with x hfx hgx hadd haf hbg
  change (a • f + b • g : Lp H 2 μ) x ∈ Y
  rw [hadd]
  change (a • f : Lp H 2 μ) x + (b • g : Lp H 2 μ) x ∈ Y
  rw [haf, hbg]
  exact hY hfx hgx ha hb hab

lemma values_bounded {Y : Set H} (hY : Bornology.IsBounded Y) :
    Bornology.IsBounded (values μ Y) := by
  obtain ⟨C, hC0, hC⟩ := hY.exists_pos_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨(measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * C, ?_⟩
  intro f hf
  change (∀ᵐ x ∂μ, f x ∈ Y) at hf
  exact Lp.norm_le_of_ae_bound hC0.le (hf.mono (fun x hx => hC (f x) hx))

lemma lp_weak_compact {Y : Set H} (hY : IsClosed Y) (hB : Bornology.IsBounded Y)
    (hC : Convex ℝ Y) : IsCompact (toWeakSpace ℝ (Lp H 2 μ) '' values μ Y) :=
  weak_compact (values_closed μ hY) (values_convex μ hC) (values_bounded μ hB)

theorem whole : type_of% @OMA.S_mo_476361.main := by
  intro X _ μ _ p Y hY hC
  exact lp_weak_compact μ hY.isClosed hY.isBounded hC

end D7Weak

theorem OMA.solution : type_of% @OMA.S_mo_476361.main := D7Weak.whole
